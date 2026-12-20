> **Audit B15 (19 Dec 2026, AUDIT-B15.md) on Section 25: PASS on premises.** `theoremA5`: 0 unadopted premises. `theoremB6_*`: one explicit named non-adopted premise, `HonestProverAllocSucceeds`, and no hidden condition (closure scan of 30,454 constants). Correction: that premise is NOT limited to small allocations. V3 is 816 bytes, but V4-V6 cover prover buffers up to 8 MiB and 16 MiB, and V4/V6 quantify over whole size intervals, including sizes the prover never requests. The earlier description "under 1 KiB" (given to the owner on 19 Dec) was wrong.

> **AUDIT-FINAL-2 (19 Dec 2026, independent re-audit of 2f28b26bb16): RELEASE-READY for the native-SOL F1+F2 soundness scope at the HVZK pin 1b85fbcc301.** Independent clean replay 1,133/1,133 dirty modules (10,702 closure) from an empty object directory against the pinned base only; translation recipe regenerated 18/18 byte-identical from a fresh export; the appended unrounded bounds are on the identical bad event, domain, adversary and budget (Lean.Expr equality checks); exactSoundCost unchanged since 13 Dec and its per-query constant traced to C(9557,22)/C(262144,22); theoremA5 104.141939 bits, theoremB6_* 103.102108 bits at Q = b.work = 2^64, k = NU = 2^20. Axioms 89 / 114 / 114 (Lean core + frozen Aeneas externals). Premises: A5 none unadopted; B6 exactly one explicit premise, HonestProverAllocSucceeds. Out of scope: privacy (F3), SPL, multi-instruction transactions, compiled-SBF refinement; payout non-vacuity rests on ValidWithdrawalExecutes plus devnet evidence. Open minor item F-6: two 4th-decimal rounding typos on secondary ledger rows.


> **Final repair (19 Dec 2026, e2e-final-repair 172f6c5e0f7, NOT YET RE-AUDITED).** F-1: all witnesses updated; clean replay of 13 targets from an empty object directory against the 1b85fbcc301 objects only, 1,133/1,133 dirty modules (10,702 in all), exit 0, peak 6.85 GiB, 0 swaps. F-3: no change to premises, adversary, budgets or metric; the headline theorems now also state their unrounded bounds. The (Q+k)/2^100 headline was a rounding of the existing exactSoundCost (per-query term 1.8126/2^105). At Q = b.work = 2^64, k = NU = 2^20: theoremA5 104.14 bits; theoremB6_* 103.10 bits (union bound kept: the F1 and F2 bad events were shown to be genuinely different, E2EExtractionEventProbe). This supersedes the 98.98-bit figure above, which is the rounded bound. F-2: the translation recipe regenerates all 18 Lean inputs byte-identically from the exported 1b85fbcc301 tree (14 generated, 2 shared, 2 hand-authored bridge files with no axioms). Next gate: independent re-audit.


> **AUDIT-FINAL (19 Dec 2026, pre-release audit of 6635ac3c7ef): HOLD.** Clean replay against 1b85fbcc301 objects only: theoremA5 and theoremB6_* compile and their axioms are clean (89/114/114, no unadopted premise on A5; one explicit premise HonestProverAllocSucceeds on B6). But (F-1) the conditional non-vacuity examples do NOT compile clean: E2ETheoremA4WitnessV6, E2ETheoremA5WitnessV7 and E2ETheoremB6WitnessV7 call the pre-19-Dec signatures, and earlier passes loaded stale 16 Dec objects from stacked LEAN_PATH directories; (F-2) the translation recipe at 1b85fbcc301 does not regenerate cleanly (stale SHA256SUMS, hand-written WrapD bridge, 51 stale Rust files and verifier.json on this branch); (F-3) **correction: theoremB6_* gives 98.98 bits, not 100**, at Q = 2^64, k = 2^20 (bound 2^-34.98), because the F1 and F2 SHA-256 terms are each (Q+k)/2^100 and are added by a union bound; theoremA5 gives (Q+k)/2^100 + 2^-119.4, i.e. 100 bits to six decimal places (strictly 100 - 8e-14). The 100-bit release target is unchanged; B6 does not yet meet it.
>
> **Final-repair branch (`e2e-final-repair`, 19 Dec 2026, Sections 26–27):** F-1, F-2, and F-3 are repaired and replayed cleanly (awaiting independent re-audit). (F-1) All V6–V9 witnesses and both conditional non-vacuity modules are updated to current `theoremA5`/`theoremB6_*` signatures and replayed from an empty object directory against pinned `1b85fbcc301` objects only (`1,133/1,133` dirty modules, `10,702` total, `0` failures, `0` swaps, peak RSS `6.85 GiB`; axioms `89/114/114`, `0` forbidden). (F-3) Retaining the proved unrounded verifier bound (`exactSoundCost`) in `theoremA5` and the proved unrounded wallet bound (`theftSha6`) in `theoremB6_unified`/`theoremB6_inMemory`—with zero changes to premises, adversaries, budgets, `k`, `NU`, or work metrics—gives `8.2428 × 10^-13 < Q / 2^104` (**104.14 bits**) on `theoremA5` and `1.6947 × 10^-12 < b.work / 2^103` (**103.10 bits** at `b.work = 2^64, k = 2^20, NU = 2^20, t = Q_hkdf = 2^64, seen ≤ 2^80`) on `theoremB6_*`, machine-checked in `E2ETheoremB6Release.lean`. (F-2) All 51 stale Rust files and `verifier.json` match `1b85fbcc301` verbatim, `HVZK-SHA256SUMS` and `run_all.sh` + `verify-hvzk.py` + `emit.sh` (`ASPIS_TOOL_HASHES=record`) regenerated and verified all 18 inputs byte-identical (`exit=0`, `852.96 s`, peak RSS `2.63 GiB`, `0` swaps). Finding F-4 (inherited conditional-witness fidelity notes) and the explicit non-adopted premise `HonestProverAllocSucceeds` on `theoremB6_*` remain unchanged.


> **Audit B14 (19 Dec 2026, AUDIT-B14.md) on Section 23.** `theoremA5`: no unadopted premise remains (V1 and V2 rows match the owner's 19 Dec decisions, `SourceStartClean` is a genuine deployment condition, V7 proved with exact evaluation equality). `theoremB6_*`: V3-V6 are NOT discharged. `FwalletAllocAbort` branches on one global `ProverAllocAvailable`, so B6 covers the real wallet only when every allocation succeeds, and a failure on an unused size shuts off all honest payments in the model; the real prover also updates `nonce_store` (prover.rs:314) before the allocations that can fail, which the abort model omits. Several adoption dates in Section 23 are mis-cited (B14-2).

> **Audit B13 (18 Dec 2026, AUDIT-B13.md §1.4): unadopted premises of the HEADLINE theorems.** Correction to earlier summaries: `theoremA5` and `theoremB6_*` are conditional on seven premises that are neither adopted rows nor named cryptographic assumptions. V1 `SourceStart.boxFromVec : BoxArrayFromVec8 Lane12` (Box/try_from value preservation); V2 `SourceStart.hInitBody` (readback of `invoke_signed_copy_owner_and_account_v1` during `AS8I`); V3-V6 (B6 only) four honest-prover allocation-success premises (`reserve72`, `hAlloc57`, `halloc`, `havail8`), refutable under an out-of-memory model; V7 (B6 only) `ProgReadsBounded 1587` on the frozen `loadedProgram`, dischargeable in Lean. `StdRows3` was adopted on 2 Dec 2026 (correcting Section 22.3). On Section 22: no contradiction derived; round 6's call fields are under-constrained; the concrete infrastructure has a synthetic loader key and an upload that mints lamports. Owner decision pending on V1-V6.

> **Audit B12 (18 Dec 2026, AUDIT-B12.md) on Section 21.** No contradiction was derived from `ValidWithdrawalExecutes` with the adopted rows over the seven-round devnet-ordered history; the headline theorems are isolated from it. Open defects: (1) conjunct 18's `ProgReadsBounded 1587` hides universal quantifiers over oracle answers, and the examples still carry the `SourceStart` binders `BoxArrayFromVec8 Lane12` and `hInitBody` and (B6) the `StdRows3` bundle outside the named hypothesis; (2) round 6 is rejected by the consumed nullifier before the verifier is reached; (3) the concrete registry and entry accounts fail the adapter's cross-field checks; (4) the runner still commits `.direct` proof-upload calls unconditionally. Section 21 is not yet established.

> **Audit B11 (18 Dec 2026, AUDIT-B11.md) on Section 20.** No contradiction was derived from `ValidWithdrawalExecutes` with the adopted rows for a well-formed deploy state; the double-spend round and the B6 seed-law support are confirmed. Open defects: (1) `nonvacuity_theoremA5_conditional` and `_B6_conditional` carry hypotheses beyond `ValidWithdrawalExecutes` and adopted rows (`hInfraForgedTail`, `hPostMarkerEntry`, `hForgedProofEntry`, inherited `SourceStart` binders, and for B6 three `ProgReadsBounded 1587` binders); (2) round 5's forgery is rejected by the first sumcheck consistency check, independent of the hash oracle, keeps a stale marker, and lacks a `solanaSpec` rejection proof; (3) the deploy state uses synthetic keys and a pre-funded vault; the lane's own all-zero inhabitant contradicts `hInfraForgedTail`. Section 20 is not yet established.

> **Audit B10 (18 Dec 2026, AUDIT-B10.md): Section 19's conditional non-vacuity is not sound as stated.** `ValidWithdrawalExecutes` together with the adopted rows implies `False`: its deploy state holds no verifier-infrastructure accounts, while the adopted entry-data rows require a 128- or 256-byte registry account (`AuditB10Indep`, Probe A2). The consistency theorems concern stand-in functions and a local account type, not the stated hypothesis. The B6 example's `outside := H0` does not place `H0` in the seed law's support; the double-spend example is rejected for a marker-size mismatch (192 vs 208 bytes), not for an occupied nullifier; the cryptographic forgery is not part of the history. Section 19's claims are withdrawn pending repair. `theoremA5` and `theoremB6_*` use neither completeness rows nor `ValidWithdrawalExecutes`.

> **Audit B9 (18 Dec 2026, AUDIT-B9.md): Section 17's V9 payout witnesses are VACUOUS.** From the pre-genesis state no `AS8C` checkpoint is ever created, so round 2 (`ASQ8`) cannot decode the Pool-owned checkpoint and the hypotheses imply `False` (`AuditB9Indep.nonvacuity_A5_payout_v9_hypotheses_false`, `..._B6_...`). Execution, commit and double-spend facts (`hWdrExec`, `hWdrCommitH0`, `hDblFail`, ...) were free hypotheses, not derived; rows 26-28 are false for real Agave as stated. The claims of Section 17 are withdrawn. `theoremA5` and `theoremB6_*` are unaffected and use no completeness row.

> **AUDIT-B8 (16 Dec 2026, independent, docs/end-to-end/AUDIT-B8.md).** The V8 payout witnesses are VACUOUS: hWdrCommit quantifies terminalCallSucceeded over every oracle H for a fixed cWdr, which is false (AuditB8Indep.nonvacuity_A5_and_B6_payout_v8_hypotheses_false). Completeness rows 4 and 8 are false for real Solana as stated (unbounded Vec beyond the 32 KiB heap; unbounded hashv slices beyond the 20,000 cap) and rows 4-5 bundle functional equalities. Without AgaveExecutesPoolEntrypointRow the runner pays out by fiat. Further blockers to a solanaSpec-executed payout: invoke_for_return_data_v1, invoke_signed_copy_owner_and_account_v1, find_program_address, AccountInfo lamports, Rent.minimum_balance, besides the six in E2EWitnessV8Obstruction. Headline theoremA5 / theoremB6_* remain unaffected and use no completeness row. Section 16's non-vacuity claims are withdrawn.

> **AUDIT-B7 (16 Dec 2026, independent, docs/end-to-end/AUDIT-B7.md).** V7 witnesses: no contradiction found; boxFromVec, hInitBody and hWdrDepth satisfiable. They exercise pre-genesis initialisation, the deposit path and a rollback, but NO committed withdrawal: payouts, spend root checks, nullifier uniqueness and honest-note theft are not exercised. The obstruction is genuine: a committed withdrawal entails ClaimsBoxOK (opaque Vec::try_reserve_exact, into_boxed_slice, Box::try_from), VerifierSevenAllocsOK and opaque program-id bindings; the same opaque write/syscall externals block a derived deposit trace, and preGenesisExecRunner commits AS8I/AS8D from magic bytes alone (a runner defect to repair). nonvacuity_theoremB6_preGenesis_v7 omits vault solvency and both bounds from its stated conclusion; AuditB7SelfProbes.lean:42 cites a nonexistent lemma.

> **AUDIT-B6 (16 Dec 2026, independent, docs/end-to-end/AUDIT-B6.md).** Headline theoremA5, theoremB6_unified and theoremB6_inMemory survive (no vacuity; frameFacts discharge adds no adversary restriction). The Section 14 witnesses are VACUOUS: s0_v6 holds Pool lanes, so SourceStart.hClean (PreInitClean) is false (s0_v6_not_preInitClean); more generally PoolTreeStateInv contradicts PreInitClean, so SourceStart holds only pre-genesis and a deployed pool is covered only by replaying genesis inside nPre. The AuditB6Probes deposit and withdrawal refutations are vacuous (one-entry trace hypotheses contradict processTraceAt7S). hDepTrace, hWdrTrace, hWdrLoad, hWdrAcceptH0 are unconstructed. Budgets t = 1024 and b.work = 1588 are below one verification. realWalletPhi6 has one bit of entropy per user. Section 14's non-vacuity claims are withdrawn.

# End-to-End Soundness Ledger (`e2e-sound`)

> **13 Dec 2026, owner decision:** the four runtime rows `PreprocessFeePayerOwnerRow`, `SignedCopyCpiReadbackRow32`, `CpiReturnDataAttributionRow`, and `AgaveExecutesPoolEntrypointRow` are **ADOPTED** (`R`). Rows 3 and 4 form the trusted toolchain boundary (rustc/SBF compiler, Charon/Aeneas translation, Agave execution), not Solana runtime facts. All sections below (Sections 2, 8, 9, 10, and 11) use this single consistent classification.

> **14 Dec 2026, independent audit ([AUDIT-B2.md](AUDIT-B2.md)) and repair log (Section 11):** Theorem B2 (`theoremB2`, `theoremB2_inMemory`, `theoremB2_browser`), `pool_redirect_chronological_of_hkdf_prf`, and both Theorem B2 non-vacuity theorems are **VACUOUS as stated** (confirmed in Lean in `proofs/end-to-end/audit/AuditB2Vacuity.lean`; F-1, F-2). Superseded claims: 'Theorem B2 closed numeric bound' and 'hReal discharged with no residual'. Repaired theorems (`E2ETheoremB2KeyRepair`, `E2ETheoremB2KeyRepairNonVacuity`, `E2ETheoremA3`, `E2ETheoremB3`, `E2ETheoremB3PoseidonBudget`) and the remaining open items are tracked in Section 11.

> **14 Dec 2026 13:20, second independent audit ([AUDIT-B3.md](AUDIT-B3.md), machine-checked probes in proofs/end-to-end/audit/AuditB3Probes.lean):** the B2 contradiction is genuinely repaired (for NU >= 1), Theorem A3 genuinely covers pools reachable from deployment, and F1/F2 now share one measure and one oracle. But Theorem B3 is NOT yet one experiment: F1 and F2 run the adversary differently (randomness-blind honest calls in F1, different verdict branching, prior rounds invisible to F2, per-honest-call query charge 1,526 instead of 786,507); subtracting ExtractedHonestKeyHit removes key-recovery theft of unspent honest notes from the bad event; no witness instantiates all hypotheses of theoremA3 or theoremB3; nine probability/work parameters are unlinked. Section 11's claims for F-3, F-4, F-1/F-2 witness scope and F-7 are overstated.

> **15 Dec 2026, third independent audit ([AUDIT-B4.md](AUDIT-B4.md), probes proofs/end-to-end/audit/AuditB4Indep.lean):** the B4 non-vacuity witness is inconsistent (Lean derives False from hreturned: 1,024 column-8 entries required, fixture has 0); the advertised A3 witness deposit cannot load (768-byte lane vs empty account data); the Poseidon2 collision assumption as stated absorbs part of the theft conclusion (unrestricted salt existential); synchronisation gives receipt correspondence, not identical traces; positive budgets still permit calls = []; root-history/same-note coverage needs a qualifying initialisation ledger; Q_P_adv, Q_P_hon, t, Q_hkdf unmetered. Section 12 non-vacuity and collision-reduction claims are REOPENED. Genuine: shared law and oracle, corrected branching, key-hit subtraction removed, 8-attempt SHA cap 28,424,750.

> **16 Dec 2026, fourth independent audit ([AUDIT-B5.md](AUDIT-B5.md), probes proofs/end-to-end/audit/AuditB5Indep.lean):** theoremA4 and theoremB5 hold up on vacuity, the bounded-collision reduction (collision found within budget), receipt-sublist synchronisation, the HVZK lift and the numbers. CONFIRMED: both release-sized non-vacuity witnesses use threeRoundRunner, which never changes account data, so no deposit or withdrawal can commit (Lean derives False); B5's witness also sets all query counts to 0; pathLedger_of_deployed_history needs SourceStart and frameFacts premises absent from the headline statements and from Section 13.1. Non-vacuity remains OPEN.

## Scope, pin, and binding owner decisions

This ledger tracks the unified end-to-end soundness integration branch `e2e-sound`. Per the binding owner decisions of 13 December 2026, the first composed end-to-end theorem covers soundness only (Track F1 funds custody and UTXO conservation together with Track F2 knowledge soundness and redirect resistance) for native SOL vaults only. Track F3 privacy and SPL token vault exhaustiveness are out of scope for this first composed theorem and follow afterwards.

All modules on `e2e-sound` target one frozen release pin, the HVZK `main` line commit `1b85fbcc301` (10,335 replayed base modules, pole-free HVZK prover with `Kpole = 0`, and opaque `AspisX1.r1_pool_adapter.pool_program_id` and `AspisX1.r1_pool_adapter.registry_program_id` in `proofs/extracted/relayer-base/verifier/src/AspisX1/FunsExternal.lean`). Because the covered code sits on the HVZK pin rather than the later Faerie Gold fix, the duplicate-salt (Faerie Gold) issue remains in scope of the covered code: an attacker can create fake payments, but cannot steal funds. The Faerie Gold port follows after the first composed soundness theorem.

The owner decisions of 10 December, 11 December, and 13 December 2026 fix the trust boundary for this branch:

- Adopted standard cryptographic assumptions (`S`): the SHA-256 random-oracle model, `Poseidon2CR3Bound` (`B1`), `NoteCommitmentZeroPreimageBound` (`B2`), the 10 December assumptions `N1` to `N4` with computation time `t` and key custody `Q7`, and the 13 December HKDF-SHA256 PRF key-independence assumption (per-user keys derived from the user's secret are computationally indistinguishable from independent uniform keys).
- Adopted Solana runtime and Rust library rows (`R`): the 10 December rows `A1` to `A7` and `carrierFaithfulAt`, the 11 December G2/G3/G5 rows (`WriteOwnAccountBoundsRow`, `ZeroAssignAtomRow`, `ZeroAssignCpiLog32`, `SystemCreationLog`, `AssignSetsOwnerRow`, `UnseededWritableRow`, `TransferPreservesRow`), and the 13 December rows `runtimeLogReturns`, `AllocatePreservesOwnerRow`, `CopyOwnerAndAccountFrame`, and `DataIsEmptyLink` (merged from `e2e-assume` in `proofs/end-to-end/E2EAdopted20261213.lean` and verified against the unified `1b85fbcc301` objects in Section 6).
- Explicitly not adopted (`O-ref`, proved formally independent of the frozen translations in `proofs/end-to-end/E2ESameHashAndClaimsBoxObstruction.lean`): `SameHashBytes` (equality of opaque `AspisX2` and `AspisX1` `Hash.to_bytes`) and `ClaimsBoxOK`.

### Classification key

Every unpacked hypothesis in Sections 2 and 3 is classified into one of six categories:

- `D`: Discharged by a Lean proof (with discharging theorem cited).
- `S`: Owner-adopted standard cryptographic assumption.
- `R`: Owner-adopted Solana runtime or Rust library row.
- `O-ref`: Open source-refinement or implementation correspondence gap (cannot be adopted as a cryptographic assumption).
- `O-prob`: Open probability, counting, or running-time bound.
- `O-other`: Other open premise, modelling restriction, parameter regime, or scope exclusion.

---

## 1. Progress log (unification pass)

No new "under explicit conditions" wrappers were introduced, and no premise was moved into a new binder or structure. The unification pass made three concrete changes on `e2e-sound`:

1. **Single HVZK pin (`1b85fbcc301`) and single copy of each module**: `proofs/extracted/` (`AspisX1`, `AspisX2`, `WrapD`) and `build/proofs/frozen-pin/pin/packages/client-quick/src/ProverAspis/` were updated to `1b85fbcc301`, removing both `AUDIT_POOL_PROGRAM = 4hxEyo...` (`f1-harvest`) and `AUDIT_POOL_PROGRAM = FWWkFS...` (`f2-law`) in favour of the frozen opaque externals `r1_pool_adapter.pool_program_id` and `r1_pool_adapter.registry_program_id`. The verified 617-module F1 harvest closure (`E2EHarvestRichRecorded`, `E2EHarvestConcreteIds`, and dependencies) was unified onto `e2e-sound` with one copy of each of the five previously diverging `E2E*.lean` files (`E2ECampaignConservation`, `E2ELeafProvenanceInvariant`, `E2ENativeDebitsJoin`, `E2ENativeFaithfulJoin`, `E2ESplDebitsJoin`). Three F2 dependency files (`F2FacOracle.lean`, `F2FacChallenge.lean`, `F2FacReduction.lean`) that were missing from `f2-law`'s git tree were restored from commit `50d9db181ca` so the unified branch builds from source without stale host caches. All 455 F2 headline overlay modules plus the two changed/added F1 modules compiled against the single `1b85fbcc301` object set, and a joint import check confirmed that F1 and all four F2 headlines load together in one Lean environment.
2. **Program-ID wiring in `rich_funds_recorded` (before/after)**:
   - *Before* (`archive/codex/f1-harvest-20261212`, `aba5e1278d9`): `AspisE2E.PortH.G3.rich_funds_recorded` concluded only `campaignMass U g bad ≤ (T : ℚ) / 2 ^ 100`, leaving `E2EHarvestConcreteIds` and `AspisE2E.ReleaseIds.pinned_snapshot` unwired.
   - *After* (`e2e-sound`, `proofs/end-to-end/E2EHarvestRichRecorded.lean`): with zero added hypotheses, `rich_funds_recorded` concludes both `campaignMass U g bad ≤ (T : ℚ) / 2 ^ 100` and that every logged verifier CPI reply in every committed Pool root of `ts H` binds the opaque `r1_pool_adapter.pool_program_id` and `registry_program_id` to what that call authenticates (`∃ p reg, ReleaseIds.Binds p reg ∧ ReleaseIds.AtSnapshot dc lc infos' p reg`), and under `ReleaseIds.ReturnedIds` (applied via `ReleaseIds.pinned_snapshot`) authenticates `(ReleaseIds.poolId, ReleaseIds.registryId)`.
3. **`f16-g1` unsatisfiability obstruction proved and unsound tip excluded**: `proofs/end-to-end/E2EHarvestReachedVerifierObstruction.lean` proves that `archive/codex/f16-g1-codex-20261211`'s universal `∀ H` reached-verifier agreement hypothesis against a single physical oracle `K` is jointly unsatisfiable whenever a committed terminal root reaches at least one verifier SHA-256 query (`not_all_oracles_cpiVerifierSdkAgreeAt`, `not_all_oracles_actualInvocationVerifierAt`, `actualVerifier_contradiction_at_flipped_oracle`). `rich_funds_gap_of_actual_reached` is not carried; only the sound single-world reached-verifier transport lemmas are carried.

### 1.1 Progress log (F1 validator-trace and runtime-boundary pass on `e2e-trace`)

On `e2e-trace` (branched from `e2e-sound` at `975b0960e70`), all five merged `e2e-assume` modules compiled cleanly against the single `1b85fbcc301` object set (Section 6), and the F1 headline `AspisE2E.PortH.G3.rich_funds_recorded` was restated so that transaction coverage, sequencing, threading, root success, and the quadratic width condition are proved by construction, while the remaining four Solana runtime and toolchain boundary premises were isolated as minimal named rows with all Aspis Pool and verifier code proved away. On 13 December 2026 the owner adopted all four rows (`R`, Section 2.4; rows 3 and 4 form the trusted toolchain boundary).

**Premise-count change on `AspisE2E.PortH.G3.rich_funds_recorded` (before `975b0960e70` → after `e2e-trace` + 13 Dec owner adoption)**:
- Open `O-prob` hypotheses: **1 → 0** (`T ≤ 2 ^ 100 → (T + W) ^ 2 ≤ 2 ^ 140 * T` removed and proved from `W ≤ 7844 * T ≤ 8064 * T`, which is also added to the conclusion).
- Open `O-ref` hypotheses: **6 → 0** (`recordTx`/coverage and `RootSuccess` removed and proved by construction; `balanceFootprint`, `TerminalCreationCopyVisible`, `ReplyCell`, and `hProc` reduced to the four minimal rows in Section 2.4, all adopted `R` on 13 December 2026).
- Structural `O-other` hypotheses removed by construction: **2** (`hSeq : Transactions13` and `Thread21` removed and proved by construction, together with unconstrained parameters `pick`, `raw`, and `after`).
- Adopted `R` hypothesis wired directly: `logged` now uses `AspisE2E.Adopted20261213.runtimeLogReturns` (definitionally equal to `Labelled.runtimeLogReturns`, adopted 13 December 2026).

**Before/after changes to parameters and work metric (audited per `AGENTS.md` §3)**:
- *Before* (`975b0960e70`): `rich_funds_recorded` took arbitrary `pick : List VisibleCall → Execution21 → Nat`, `raw : List VisibleCall → List ObservedTransaction13`, and `before after : (Bytes → State) → PhysicalAccountState`, set `projectTx stream := (raw stream).map (recordTx pool stream (pick stream))`, charged only admitted proof slots (`ownCompressions tr.reads + tr.perms.length + tr.slots.length ≤ T`), assumed `hSeq`, `ConcreteTx` (bundling `Thread21`, `RootSuccess`, `hProc`, `ReplyCell`, `TerminalCreationCopyVisible`, and forcing `receiptCoverage` via `recordTx`), `balanceFootprint`, and the open quadratic side condition `T ≤ 2 ^ 100 → (T + W) ^ 2 ≤ 2 ^ 140 * T`.
- *After* (`e2e-trace`, `proofs/end-to-end/E2EHarvestRichRecorded.lean`): `pick`, `raw`, and `after` are replaced by a single oracle-independent pre-campaign chain state `initialState : PhysicalAccountState`, a deterministic per-call validator runner `runner : CampaignValidatorRunner pool` (containing operational data only and zero `Prop` fields), and `rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7`. The transaction log is `campaignTxLog pool runner initialState ((eval H driver).2.map ShaFrame.visible)`, and `after H` is `campaignFinalState pool runner initialState ...`. The work hypothesis is tightened from `tr.slots.length` to `n` (`ownCompressions tr.reads + tr.perms.length + n ≤ T`, charging one unit per submitted campaign call, since `submitTrace_slots_le_rounds` proves `tr.slots.length ≤ n` and uncharged non-terminal deposits would allow `W ≫ 2 ^ 70` at `T = 1`). Each transaction's CPI subtree is typed as `NonPoolBody pool` (zero recursive/nested calls to `pool`, matching Aspis Pool's CPI set and `require_transaction_level_invocation_v1` stack-height rejection). Under these definitions, `Transactions13`, `Thread21`, `RootSuccess`, `receiptCoverage`, `W ≤ 7844 * T ≤ 8064 * T`, and `T ≤ 2 ^ 100 → (T + W) ^ 2 ≤ 2 ^ 140 * T` are proved theorems (`proofs/end-to-end/E2EHarvestCampaignTrace.lean`), and `rich_funds_recorded` exposes only `AdoptedTxRows` (owner-adopted rows) plus the four separate top-level proposed Solana runtime rows (`proofs/end-to-end/E2EHarvestProposedRuntimeRows.lean`).
- *Non-vacuity*: `proofs/end-to-end/E2EHarvestNonVacuity.lean` exhibits a concrete 3-round native-SOL campaign (`n = 3`, `T = 3`, one committed `AS8D` deposit crediting `vault` from `5_890_880` to `6_890_880` lamports, one committed `ASQ8` withdrawal debiting `vault` to `4_890_880 ≥ 890_880` lamports and crediting `dest` to `3_000_000` lamports, and one rejected Pool instruction rolling back via `FeeRollback43` while debiting a System-owned `payer` by `5_000` lamports per transaction), proves `work`, `PreprocessFeePayerOwnerRow`, `preprocess13`, `FailedTransactionRow43`, `hNatRent`, `hNatInit`, and the 3-transaction trace shape unconditionally (`threeRound_work`, `threeRoundRunner_all_tx_preprocessing`, `s0_native_vault_init`, `threeRound_trace_shape`), and instantiates `rich_funds_recorded` directly (`nonvacuity_rich_funds_recorded_three_round`, classified `NONVACUOUS=RELATIVE` with respect to the opaque `AspisX1`/`AspisX2` external calls).

---

## 2. Track F1 headline (`AspisE2E.PortH.G3.rich_funds_recorded`)

### 2.1 Complete current statement

Source: `proofs/end-to-end/E2EHarvestRichRecorded.lean:94-182`.

```lean
theorem rich_funds_recorded {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (choose : S → ShaHistory → Selection (ShaCall Unit))
    (update : S → (c : ShaCall Unit) → c.Answer → QueryProgram S)
    (n : Nat) (state : S) (padding : EntryContext)
    (T : Nat) (positive : 1 ≤ T)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (initialState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (natives : List NativeVaultSpec) :
    let projectTx := campaignTxLog pool runner initialState
    let transactions := visibleTransactions projectTx
    let driver := canonicalShaCampaign dc lc (driverSelector choose) (driverUpdate update) n state []
    let prep := sourcePrep dc lc
    let flow := Rich.nextFlow (Rich.prepare dc lc) (driverSelector choose) (driverUpdate update)
    let initial : S × ShaHistory := (state, [])
    let ticks := List.map (frameTick prep)
    let adv := fun H => Rich.atWorld H (Rich.live flow padding n initial (T + 11 * T))
    let ts := fun H => transactions (eval H driver).2
    let before := fun (_ : Bytes → State) => initialState
    let after := fun H => campaignFinalState pool runner initialState ((eval H driver).2.map ShaFrame.visible)
    ∀
    (work : ∀ H,
      let tr := submitTrace dc lc R0P.poseidonPermutation choose update H n state []
      ownCompressions tr.reads + tr.perms.length + n ≤ T)
    (adoptedTx : ∀ H, ∀ t ∈ ts H, AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports natives
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H) t)
    (hFeePayer : ∀ H, ∀ t ∈ ts H, t.1.committed = true →
      PreprocessFeePayerOwnerRow system t.1)
    (hPoolExec : ∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnv H r) r)
    (hRetAttr : ∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc))
    (hCopyVis : ∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log)
    (hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin)
    (hNatInit : ∀ nv ∈ natives, AspisRefine.NativeSol.NativeVaultShape pool (initialState nv.vaultKey) ∧
      nv.rentMin ≤ (initialState nv.vaultKey).copied_lamports.val)
    (logged : AspisE2E.Adopted20261213.runtimeLogReturns),
    let W := attemptPeak driver transactions pool T
    let p := quotaReport padding D d T T driver ticks transactions pool
    let bad := fun H => rosterBad D d ContractAny (adv H) T dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports ts before after natives H
    let U := Rich.exposure flow padding n initial D d T T ∪ support (receipt padding D d T driver ticks)
    ∀ g : Bytes → State,
    reportProbability p Report.collides ≤ epsP2Coll (T + W) →
    reportProbability p Report.opens ≤ epsZeroPreimage (T + W) →
    W ≤ 8064 * T ∧
    campaignMass U g bad ≤ (T : ℚ) / 2 ^ 100 ∧
    (∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ env ix accounts sg b a ok body log,
        r = .call ix accounts sg b a ok body → ix.program_id = pool →
        processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (fun ix' infos' _ =>
          (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
          (AspisE2E.ReleaseIds.ReturnedIds →
            AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
            AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId)))
```

### 2.2 Unpacked F1 structures, inductives, and callbacks

1. `DoubleSpendRowsE2E` (`proofs/end-to-end/E2EAssembly.lean:78-117`) bundles 32 fields: four deployment identities (`systemId`, `tokenId`, `hPoolNeSys`, `hPoolNeTok`), eleven SDK borrow and builder rows (`eqRow`, `bytesRow`, `clone`, `metas`, `builders`, `createMeta`, `allocateMeta`, `assignMeta`, `transferMeta`, `hBorrowCarried`, `hLamportsCarried`), and seventeen post-state and CPI boundary or frame rows (`createExecute`/`createBoundary`/`createFrame`, `unsigned`/`unsignedFrame`, `signed`/`signedFrame`, `VerifierAccepts`/`response`/`verifier`/`verifierBoundary`/`verifierFrame`, `execute`/`boundary`/`frame`, `writePost`/`writeBoundary`/`writeFrame`, `lamportPost`/`lamportBoundary`, `ownerRow`). `rowsAtOracle` lifts this single physical record to the oracle-parametric `DoubleSpendRowsE2ES` family for every `H`.
2. `CampaignValidatorRunner` and `campaignTxLog` (`proofs/end-to-end/E2EHarvestCampaignTrace.lean:78-192`): `CampaignValidatorRunner pool` holds pure operational execution data (`metas`, `signers`, `preprocess`, `postState`, `rollbackState`, `body : ... → NonPoolBody pool`, `nonTerminalCommitted`, `extraLog`) and zero `Prop` fields. For each submitted `VisibleCall` in `stream`, `stepTx` constructs one `ObservedTransaction13` threading `before` from the previous `after`; on a terminal Pool call (`c.pool = pool ∧ hasTerminalMagic c.data`), `committed` and `ok` are set to `terminalCallSucceeded pool c ans`, while non-terminal Pool calls (`AS8D` deposit, `AS8I` initialize, `AS8C` checkpoint, or rejected calls) take `runner.nonTerminalCommitted`. From `campaignTxLog`, `campaignTxLog_transactions13`, `campaignTxLog_committed_thread_and_success`, `campaignTxLog_receiptCoverage`, `campaignTxLog_attemptPeak_le_7844`, `campaignTxLog_attemptPeak_le_8064`, and `campaignTxLog_quadratic_room` prove `Transactions13`, `Thread21`, `RootSuccess`, `receiptCoverage`, `W ≤ 7844 * T ≤ 8064 * T`, and `T ≤ 2 ^ 100 → (T + W) ^ 2 ≤ 2 ^ 140 * T`.
3. `AdoptedTxRows` and `AdoptedRootRows` (`proofs/end-to-end/E2EHarvestProposedRuntimeRows.lean:611-728`) isolate only the owner-adopted per-transaction and per-root runtime rows: `preprocess13` and `FailedTransactionRow43`, together with either `AdoptedPoolRootRows` (`RuntimeFaithfulPool33S`, `WriteOwnAccountBoundsRow`, `EntryOwner8`, `EntryData`, `EntryLamports`, `ZRowS`, `ClusterRentMinAt`) or `nonPoolRoot` (`ix.program_id ≠ pool`, `AllCallsSucceeded`, `TreeEndpoints`, `AtomPoolOwnerWrite`, `ZeroAssignAtomRow`, `NestedPoolGateS`). `concreteTx_of_adopted_and_proposed` assembles `ConcreteTx` from `AdoptedTxRows`, the proved `Thread21`/`RootSuccess`, and the three proposed Pool-root rows.
4. `rosterBad` (`E2EHarvestRosterBad.lean:81-100`) is the disjunction of `NativePayoutBad` (a tracked native vault violates `NativeVaultShape`, rent floor, additive solvency, or incurs a positive debit without a witness-backed verifier run) and existential `L : Reached.PathLedger` (a dynamically reached valid master suffix violates `utxoConservationBad`). The three 13 December System-program initialisation clauses (`AllocatePreservesOwnerRow`, `CopyOwnerAndAccountFrame`, `DataIsEmptyLink`) appear in `F16SequenceHyps6` (`E2EPortHL5Final.lean`) rather than as top-level binders of `rich_funds_recorded`, because `rich_funds_recorded` quantifies over dynamically reached `PathLedger`s.
5. `submitTrace`, `attemptPeak`, and `quotaReport`: `submitTrace` runs `n` adaptive rounds of `(choose, update)` recording SHA-256 reads (`ownCompressions`), Poseidon2 permutations (`perms`), and admitted proof slots (`slots`); `attemptPeak` takes the maximum over `H` of `7780 * localWidth T pool (ts H) + 64 * (observedPoolAttempts pool (ts H)).length`; `quotaReport` runs the counted Poseidon2 replay, extractor, and collision or zero-preimage finder, with `reportProbability` averaging over uniform extractor coins and lazy SHA-256 oracles.
6. `ReleaseIds.Binds`, `ReleaseIds.AtSnapshot`, and `ReleaseIds.ReturnedIds` (`E2EHarvestAcceptedIds.lean`, `E2EHarvestSnapshotIds.lean`): `Binds p r` asserts `r1_pool_adapter.pool_program_id = .ok p ∧ r1_pool_adapter.registry_program_id = .ok r`; `AtSnapshot dc lc infos p r` asserts that `paymentOwnedEntry (paymentCpiEntry dc lc infos)` yields `(owned, slot)` whose master account (index 1) is read-only owned by a pubkey with bytes `p`, decodes `master` with `master.verifier_policy.registry_program = r`, and checks read-only account 4 against `registryProgram`; `ReturnedIds` asserts `∀ p r, Binds p r → p = poolId ∧ r = registryId` where `poolId` (`FWWkFS...`) and `registryId` (`9pWwAc...`) are the concrete 32-byte literals checked against both pinned verifier ELFs by `check_verifier_ids.py`.

### 2.3 Track F1 hypothesis classification table

| Atomic hypothesis | Where it enters | Class | Status and citation | Lane / next action |
|---|---|---|---|---|
| `ContractAny`, `reserve`, `borrow`, `deref`, `hChunks` | `rich_funds_recorded` | `R` | Adopted verifier and Pool SDK rows (`A5`, `A7`) | Adopted; retain in composed theorem |
| `DoubleSpendRowsE2E` SDK, CPI, frame, borrow, lamport, owner rows (28 fields) | `rich_funds_recorded` (`rows`) | `R` (`D` for `∀ H` lift via `rowsAtOracle`) | Adopted `A3`, `A4`, `A6` | Adopted; retain in composed theorem |
| `preprocess13`, `FailedTransactionRow43`, `RuntimeFaithfulPool33S`, `RuntimePoolNestedOutcome15At7S`, `AtomPoolOwnerWrite`, `EntryOwner8`, `EntryData`, `EntryLamports`, `ClusterRentMinAt` | `AdoptedTxRows`, `AdoptedRootRows` | `R` | Adopted `A1`, `A2`, `A4`, `A6` | Adopted; retain in composed theorem |
| `WriteOwnAccountBoundsRow` (discharges G2 `WriteLogInBounds32`) | `AdoptedPoolRootRows` | `R` (`D` via `writeLogInBounds32_of_own_rowS`) | Adopted 11 December 2026 | Adopted |
| `ZeroAssignAtomRow`, `ZeroAssignCpiLog32` (discharges G3) | `AdoptedRootRows` | `R` (`D` via `foreignZeroAssignAtom_of_row`, `processTraceAt7S_cpiOk`) | Adopted 11 December 2026 | Adopted |
| `carrierFaithfulAt` (discharges G4 `TerminalRootAppendSoundS`) | `cellBytes1 ∘ dc` in `rich_funds_recorded` | `R` (`D` via `terminalRootAppendSoundS_of_carrierFaithfulAt`) | Adopted 10 December 2026 | Adopted |
| `logged : AspisE2E.Adopted20261213.runtimeLogReturns` | `rich_funds_recorded` | `R` | **Adopted 13 December 2026** (`E2EAdopted20261213.lean`) | Adopted and wired directly |
| `AllocatePreservesOwnerRow`, `CopyOwnerAndAccountFrame`, `DataIsEmptyLink` | `F16SequenceHyps6` (`porth6`; deferred via `PathLedger` in `rich_funds_recorded`) | `R` | **Adopted 13 December 2026** (`E2EAdopted20261213.lean`) | Adopted; available if connecting `initialize` path directly |
| `recordTx` + `ConcreteTx` coverage (`C6` / `G1`) | Removed from `rich_funds_recorded` | `D` | **Discharged** by `campaignTxLog_receiptCoverage` (`E2EHarvestCampaignTrace.lean`) | Closed |
| `T ≤ 2 ^ 100 → (T + W) ^ 2 ≤ 2 ^ 140 * T` (`T09` / `T14`) | Removed from `rich_funds_recorded`; `W ≤ 8064 * T` in conclusion | `D` | **Discharged** by `campaignTxLog_attemptPeak_le_7844`, `campaignTxLog_attemptPeak_le_8064`, `quadratic_room_of_linear_width` (`E2EHarvestCampaignTrace.lean`) | Closed |
| `hSeq : Transactions13`, `Thread21`, and `RootSuccess` (half of `C1`) | Removed from `rich_funds_recorded` | `D` | **Discharged** by `campaignTxLog_transactions13` and `campaignTxLog_committed_thread_and_success` (`E2EHarvestCampaignTrace.lean`) | Closed |
| `SameHashBytes` | Sibling `rich_funds_entry` (not a premise of `rich_funds_recorded`) | `O-ref` (obstructed) | **NOT adopted** (13 Dec); proved unprovable on frozen translations (`E2ESameHashAndClaimsBoxObstruction.lean`) | Stopped unless `Hash.to_bytes` is deduplicated into `AspisShared` |
| `ClaimsBoxOK` | Verifier slice/box boundary (absent from F1/F2 soundness) | `O-ref` (obstructed) | **NOT adopted** (13 Dec); proved unprovable on frozen translations and unneeded for soundness (`E2ESameHashAndClaimsBoxObstruction.lean`) | Stopped for soundness |
| `hFeePayer : PreprocessFeePayerOwnerRow` (reduces `balanceFootprint`) | Top-level premise of `rich_funds_recorded` | `R` | **Adopted 13 December 2026** (Solana runtime fee-payer validation); `balanceFootprint_of_preprocessFeePayerOwnerRow` removes Aspis `natives` | Adopted (Section 2.4) |
| `hCopyVis : SignedCopyCpiReadbackRow32` (reduces `TerminalCreationCopyVisible`) | Top-level premise of `rich_funds_recorded` | `R` | **Adopted 13 December 2026** (Agave CPI write-back); `terminalCreationCopyVisible_of_signedCopyCpiReadbackRow32` proves all Aspis `pair_forest` structure from `AspisX2` | Adopted (Section 2.4) |
| `hRetAttr : OnReplies log (CpiReturnDataAttributionRow dc lc)` (reduces `ReplyCell`, `C7`) | Top-level premise of `rich_funds_recorded` | `R` | **Adopted 13 December 2026** (trusted toolchain boundary: rustc/SBF, Charon/Aeneas, Agave); `replyCell_of_cpiReturnDataAttributionRow` proves `wrapperSetterReport`/`PaymentMagic` from `AspisX1` | Adopted (Section 2.4) |
| `hPoolExec : AgaveExecutesPoolEntrypointRow` (isolates `hProc`, remaining half of `C1`) | Top-level premise of `rich_funds_recorded` | `R` | **Adopted 13 December 2026** (trusted toolchain boundary: rustc/SBF, Charon/Aeneas, Agave); `RootSuccess` discharged by construction | Adopted (Section 2.4) |
| `reportProbability p Report.collides ≤ epsP2Coll (T + W)` and `... Report.opens ≤ epsZeroPreimage (T + W)` | `rich_funds_recorded` | `S` (with `C12` extractor-runtime caveat outside statistical H1) | Adopted `Poseidon2CR3Bound` (`B1`) and `NoteCommitmentZeroPreimageBound` (`B2`); `W ≤ 8064 * T` now proved | Retain `S`; keep F1+F2 across statistical H1 so `C12` is not required |
| `TreeEndpoints`, `AllCallsSucceeded`, `NestedPoolGateS`, `systemId`, `tokenId`, `hPoolNeSys`, `hPoolNeTok`, `NonPoolBody` | `AdoptedRootRows`, `DoubleSpendRowsE2E`, `CampaignValidatorRunner` | `O-other` | Structural execution-tree, stack-height, and deployment-identity premises (`C14`) | Retain as structural chain-model interface |
| `work : ∀ H, ownCompressions + perms + n ≤ T`, `positive : 1 ≤ T`, `g : Bytes → State` | `rich_funds_recorded` | `O-other` | Adversary work budget (charging every submitted call `n`) and parameter regime (`D6`) | Unify with F2 width-16 Poseidon2 and SHA work metric |
| `hNatRent`, `hNatInit` | `rich_funds_recorded` | `O-other` | Tracked native vaults must already be Pool-owned and rent-funded at `initialState` (excludes fresh vault creation in `initialize`) | Retain or relax in F1 refinement lane |
| `AspisE2E.ReleaseIds.ReturnedIds` (ELF bytes binding) | Conclusion implication of `rich_funds_recorded` (not a hypothesis) | `O-ref` | Open pinned-build evidence (see Section 5) | Pinned-build evidence item; `check_verifier_ids.py` verifies both ELFs statically |
| Aided honest users (`C15` / `M-F2-9`); SPL vault solvency (`C8` / `T07`); SBF compiler refinement (`D5`) | Scope exclusions | `O-ref` / `O-other` | `M-F2-9` required for composed F1+F2 soundness; SPL deferred per 13 Dec decision | `M-F2-9` in F2/composition lane; SPL after first composed theorem |

### 2.4 Runtime and trusted-toolchain rows adopted on 13 December 2026 (`R`)

The four rows below sit in `proofs/end-to-end/E2EHarvestProposedRuntimeRows.lean` as named `Prop` definitions (never Lean `axiom` declarations), separated from every statement about Aspis Pool or verifier code. All four rows were **adopted by owner decision on 13 December 2026**: rows 1 and 2 are adopted Solana runtime facts, and rows 3 and 4 form the adopted trusted toolchain boundary (rustc/SBF compiler, Charon/Aeneas translation, Agave execution).

1. **`PreprocessFeePayerOwnerRow`** (reduces `balanceFootprint`; Aspis `natives` discharged by `balanceFootprint_of_preprocessFeePayerOwnerRow`):
   ```lean
   def PreprocessFeePayerOwnerRow (system : solana_pubkey.Pubkey) (t : Transaction21) : Prop :=
     ∀ key, (t.entry key).copied_lamports ≠ (t.before key).copied_lamports →
       (t.before key).copied_owner = system
   ```
   - Agave reference: `svm/src/transaction_processor.rs` (`validate_transaction_nonce_and_fee_payer`) and `svm/src/account_loader.rs` (`validate_fee_payer`, requiring `system_program::check_id(fee_payer_account.owner())` before deducting fees).
   - Covers: Agave transaction preprocessing (`before → entry`) only changes `copied_lamports` on accounts owned by `system_program::id()`.
   - Does not cover: fee amounts, durable nonce account data, instruction execution (`entry → after`), or any Aspis vault property.
   - Witnesses: `preprocessFeePayerOwnerRow_sat` (fee debit on a System-owned payer preserving a Pool-owned vault) and `preprocessFeePayerOwnerRow_refutable`.

2. **`SignedCopyCpiReadbackRow32`** (reduces `TerminalCreationCopyVisible`; Aspis `pair_forest.load_terminal_inputs_v1` and `prepare_terminal_marker_v1` prefix structure proved from `AspisX2` by `terminalCreationCopyVisible_of_signedCopyCpiReadbackRow32`):
   ```lean
   def SignedCopyCpiReadbackRow32 {R : Type}
       (execute : SignedCopyOneSemantics)
       (u : InvocationPostState) (s : SignedInvocationPostState)
       (v : InvocationPostState) (w : WriteDataPostState)
       (lp : TransferLamportsPostState) :
       PhysicalAccountState → List (Entry32 R) → Prop
     | _, [] => True
     | st, e :: rest =>
         (match e with
          | .pool (.invoke_signed_copy_v1 _ _ ix infos seeds index (.Ok copy)) =>
              execute ix infos seeds index = .ok (.Ok copy) →
              ∀ account, Slice.index_usize infos index = .ok account →
                s ix infos seeds st account.key = copy
          | _ => True) ∧
         SignedCopyCpiReadbackRow32 execute u s v w lp (effect32 u s v w lp st e) rest
   ```
   - Agave reference: `program-runtime/src/invoke_context.rs` (`update_caller_account` writing mutated writable accounts back into caller `AccountInfo`s on CPI return) and `programs/aspis-pool/src/account_write.rs:146-165` (`invoke_signed_copy_v1`).
   - Covers: when a signed CPI returns an `AccountCopyV1` via `invoke_signed_copy_v1`, the returned copy equals the post-CPI physical account state at `infos[index].key`.
   - Does not cover: Aspis marker creation or PDA validation (`pair_forest`), non-writable account framing (`CopyOwnerAndAccountFrame`, already adopted), or System-program instruction semantics.
   - Witnesses: `signedCopyCpiReadbackRow32_sat` and `signedCopyCpiReadbackRow32_refutable`.

3. **`CpiReturnDataAttributionRow`** (reduces `attr` / `ReplyCell`, C7; Aspis verifier `PaymentMagic`, `wrapperSetterReport`, and `observeWrites` proved from `AspisX1` by `replyCell_of_cpiReturnDataAttributionRow`):
   ```lean
   def CpiReturnDataAttributionRow (dc : DataCells) (lc : LamportCells)
       (ix : AspisX2.solana_instruction.Instruction)
       (infos : Slice AspisX2.solana_account_info.AccountInfo)
       (ret : AspisX2.InvocationReturnData) : Prop :=
     AspisX1.process_r1_cost_probe_instruction ix.program_id
       (paymentCpiEntry dc lc infos) ix.data.slice = .ok (.Ok ()) ∧
     ∀ bytes : alloc.vec.Vec U8,
       AspisRefine.Payment.sourceReturnTrace ix.program_id
         (paymentCpiEntry dc lc infos) ix.data.slice = .ok (.Ok [(ix.program_id, bytes)]) →
       ∃ returned : alloc.vec.Vec U8,
         returned.slice.val = bytes.slice.val ∧ ret = some (ix.program_id, returned)
   ```
   - Agave reference: `program-runtime/src/invoke_context.rs` (`process_instruction`, `set_return_data`, `get_return_data`), `programs/bpf_loader/src/syscalls/mod.rs` (`SyscallSetReturnData`, `SyscallGetReturnData`), and `programs/aspis-pool/src/account_write.rs:228-235` (`invoke_for_return_data_v1`).
   - Covers: a successful verifier CPI executes the deployed verifier entrypoint and `sol_get_return_data` returns the `(program_id, bytes)` buffer emitted by the callee's `sol_set_return_data` trace.
   - Does not cover: verifier STARK verification, `PaymentMagic` dispatch, `wrapperSetterReport` semantics, or SBF compiler equivalence (`D5`).
   - Witnesses: `cpiReturnDataAttributionRowFor_sat` and `cpiReturnDataAttributionRowFor_refutable`.

4. **`AgaveExecutesPoolEntrypointRow`** (isolates `hProc`, remaining half of C1; `RootSuccess` discharged by construction in `campaignTxLog_committed_thread_and_success`):
   ```lean
   def AgaveExecutesPoolEntrypointRow (pool : solana_pubkey.Pubkey)
       (env : InvocationSyscalls7) (r : Execution21) : Prop :=
     ∀ ix infos sg b a ok body,
       r = .call ix infos sg b a ok body →
       ix.program_id = pool →
       ok = true →
       processAt7 env pool infos ix.data.slice = .ok (.Ok ())
   ```
   - Agave reference: `program-runtime/src/invoke_context.rs` (`process_instruction` / `invoke_builtin_function`) and `programs/bpf_loader/src/lib.rs` (`execute`).
   - Covers: a committed top-level instruction targeting `pool` executes the deployed SBF program translated as `processAt7 env pool infos ix.data.slice` and returns `Ok(())`.
   - Does not cover: SBF/LLVM compiler equivalence (`D5`), CPI sub-invocations, non-Pool instructions (`ix.program_id ≠ pool`), or internal Aspis Pool instruction logic (proved from `AspisX2`).
   - Witnesses: `agaveExecutesPoolEntrypointRowFor_sat` and `agaveExecutesPoolEntrypointRowFor_refutable`.

---

## 3. Track F2 headlines on `e2e-sound`

On `e2e-sound`, Track F2 has four headline theorems: two Pool-level redirect-resistance headlines (`pool_browser` and `pool_discrepancy_shared_margin`), one counted post-challenge witness-hardness headline (`abstract_chronological_witness_bound`), and one quantitative raw-SHA escape headline (`observe_escape_bound_sigmaD`). The two witness/escape headlines are not yet composed back into `pool_browser` or `pool_discrepancy_shared_margin`, and all four remain on `Phi`-fixed honest schedules rather than chain-adaptive honest users.

### 3.1 Complete current statement #1: `AspisE2E.F2Average.pool_browser`

Source: `proofs/end-to-end/f2-restate/F2AverageBrowserPool.lean:105-258` (section parameters fix `A_avail : Nat → Fin 16 → Bool`, `n : Nat`, `rawLaw : Law (Browser.Scenario n)`, `hpos : 0 < Source.weight (Browser.admission A_avail rawLaw)`, `Phi := Source.readyLaw (Browser.admission A_avail rawLaw) hpos`, `sched := Browser.entries (n := n) A_avail`, `hnonempty := Browser.pos (n := n) A_avail`).

```lean
theorem pool_browser {S UA W Aux : Type}
    (fallback : Fin (2 ^ 20) → PreparedWalletPlan)
    (abort : Browser.Scenario n → Prop)
    (aux : Browser.Ready A_avail n → Aux)
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (s0 : S) (hseen0 : (seen s0).card ≤ 2 ^ 80)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total) (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total) (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16) (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow) (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2) (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (rngCap : Nat → Nat) (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ idx (k : Fin 8), k.val < rngCap idx → avail idx k 0 = A_avail k.val 0)
    (havFail : ∀ idx (h : rngCap idx < 8), avail idx ⟨rngCap idx, h⟩ 0 = false)
    (failure : Browser.Ready A_avail n → Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool) (initial simInitial : WalletStore) (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input) (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : ∀ i : Browser.Ready A_avail n, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (own : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (camp : List TypedPublic → Aux → OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (base program : Browser.Ready A_avail n → Fin b.calls → State)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j : Fin (sched i).length => (compiledRows (sched i) j).publicInput))
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20)
    (hC : ∀ i ∈ Phi.weights.map Prod.fst,
      OwnInClass (own (publicSchedule (sched i)) (aux i)) b (camp (publicSchedule (sched i)) (aux i)))
    (hdom : ∀ i (hi : i ∈ Phi.weights.map Prod.fst), idxTableCarrier ... ⊆ dom)
    (hm_len : ∀ i ∈ Phi.weights.map Prod.fst, (sched i).length ≤ 2 ^ 20)
    (hinit_sim : simInitial.nonces.length ≤ 2 ^ 32) (hc1 : 1 ≤ b.calls)
    {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
    (dc : AspisRefine.Payment.DataCells) (lc : AspisRefine.Payment.LamportCells)
    (calls : ∀ i : Browser.Ready A_avail n,
      HonestCall.Draw Unit Bytes State (MultiTable.Seed (compiledRows (sched i))) →
      List (AspisE2E.PoolRR.PoolTerminalCall R)) :
    ∀ (A J : Fin (2 ^ 20) → Type)
      (extra : Equiv.Perm State → Bank.Coins → ∀ u, Browser.Ready A_avail n → A u)
      (adv : Equiv.Perm State → Bank.Coins → ∀ u, WalletBuilderAux dom b.calls (A u) →
        F2Reduction.Inter F2Fac.Query AspisRR.Public (J u))
      (ext : Equiv.Perm State → Bank.Coins → ∀ u, J u × List AspisRR.Public →
        F2WitnessIdeal.KQ (List (AspisRR.Public × Wspend))),
    ...
    ∀ (QA QP ne NH : Nat) (hQsum : QA ≤ QP)
    (hReal : ∀ s c' u, ∀ ω ∈ (Law.sigmaD Phi (L s c')).weights.map Prod.fst,
      cands s c' ω = (RD s c' u).realCands (raux s c' u ω) (actual s ω))
    (hOuter : ∀ s c' u, KeyUniformIndep Phi (fun i => key i u)
      (fun i => (Browser.plansOf A_avail fallback u i, extra s c' u i)))
    (hadv : ∀ s c' u a O F, (((RD s c' u).adv a).kdfQs O F).length ≤ QA)
    (hext : ∀ s c' u r F, (qs F ((RD s c' u).ext r)).length ≤ 8000 * ne)
    (hROM : ∀ s c' u, KDFRandomOracle (Law.sigmaD Phi (L s c')) (fun ω => key ω.1 u) (raux s c' u)
      ((RD s c' u).toSim).toQAlg)
    (collFound : Equiv.Perm State → Bank.Coins → (Σ i, TapeDraw sched i) → Prop)
    (hCollRed : ∀ s c', ∀ ω ∈ (Law.sigmaD Phi (L s c')).weights.map Prod.fst,
      RunNullifierCollision ((List.finRange NU).map (key ω.1)) (cands s c' ω) → collFound s c' ω)
    (hCR : ∀ s c', Poseidon2CR4Bound (Law.sigmaD Phi (L s c')).mass (QP + 8000 * ne + NH) epsP2Coll
      (collFound s c'))
    (hQP : QP ≤ 2 ^ 112) (hne : ne ≤ 2 ^ 20) (hNH : NH ≤ 2 ^ 112),
    (preparationJointLaw (Browser.admission A_avail rawLaw) page).mass
      (fun w => preparationTest abort win w.1 w.2) ≤
      rawLaw.mass (fun x => (Browser.schedule A_avail x).length = 0 ∧ abort x) +
      rawLaw.mass (fun x => 0 < (Browser.schedule A_avail x).length) *
       (((b.work + b.submissions + b.calls : ℚ) +
        ((((QP + 8000 * ne + NH : Nat) : ℚ) + 1) / 2 ^ 115 +
          3 * ((QP + 8000 * ne + NH : Nat) : ℚ) / 2 ^ 34)) / (2 : ℚ) ^ 100)
```

### 3.2 Complete current statement #2: `AspisE2E.F2Average.pool_discrepancy_shared_margin`

Source: `proofs/end-to-end/f2-restate/F2AverageInstallResidual.lean:92-262, 335` (`pool_discrepancy_route true`). It takes the same prover, verifier, wallet-store, `OwnInClass`, `hdistinct`, `hdom`, Pool `inst`/`dc`/`lc`/`calls`, and witness-reduction binders (`hReal`, `hOuter`, `hadv`, `hext`, `hROM`, `hCollRed`, `hCR`) over an arbitrary `Phi : HonestCall.Law I` and `sched : I → List CompiledPayment` (plus explicit `hA_avail`, `hreturned`, `hwt`, `het`, `hmu`, `hnu`, `hguards`), drops the `m`-linear row multiplier via `redirect_resistance_wallet7_averaged_public_aux_route true`, and concludes:

```lean
tableLawExp Phi (fun i =>
  if hi : i ∈ Phi.weights.map Prod.fst then
    (uploadLawInd ...).mass (fun d =>
      AspisE2E.PoolRR.E2EPoolTerminalRedirect inst dc lc d0 d.oracle (calls i d) (fnLog ... d))
  else 0) ≤
  ((b.work + b.submissions + b.calls : ℚ) +
    ((((QP + 8000 * ne + NH : Nat) : ℚ) + 1) / 2 ^ 115 +
      3 * ((QP + 8000 * ne + NH : Nat) : ℚ) / 2 ^ 34)) / (2 : ℚ) ^ 100 +
  (Phi.mass (Provider.bad sched hnonempty p) -
    (Provider.margin (QP + 8000 * ne + NH) + walletMargin b))
```

where `walletMargin b := ((971445 / 10^6) * b.work + (698142 / 10^6) * b.submissions + (49887 / 10^6) * b.calls) / 2^100`.

### 3.3 Complete current statement #3: `AspisE2E.F2Morning.Probe.abstract_chronological_witness_bound`

Source: `proofs/end-to-end/f2-restate/F2MorningAbstractChronological.lean:186-279`.

```lean
theorem abstract_chronological_witness_bound {I W UA Aux : Type} {D n : Nat}
    [Nonempty (Fin D)] (hn : 0 < n)
    (Phi : Law I) (m : I → Nat) (hm : ∀ i, 0 < m i)
    (rows : ∀ i, Fin (m i) → Row Compile.maskPivot F E) (fb : ∀ i, Fin (m i))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : ∀ i, Multi.ScheduleSide (rows i) (fb i) (fixedEntry (m i) (hm i)) mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : Request → CallCost) (charges : Request → CallCharges)
    (serialize : Serializer8) (exposed : ManySpend2.AspisPublication.Publication → List Bytes)
    (dec : LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (dom : Finset Bytes) (outside : Bytes → State)
    (rest : ∀ i, MultiCampaign.Rest (MultiTable.protocols (rows i)))
    (wallet : Law PC50) (avail : Nat → Fin 16 → Bool)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA) (u0 : UA)
    (eg : List Q4 → Bool) (tg g4 : PublicChallenges7 → Bool)
    (drv : List TypedPublic → Aux → OwnDriver W EntryContext Unit)
    (ownDrv : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      Driver.Script Bytes State (Reply WireI))
    (tagFn : State → Nat) (pubOfFn : EntryContext → ManySpend2.AspisPublication.Publication)
    (admFn : EntryContext → Bool)
    (p : ∀ i, Explicit AspisRR.Public (ManySpend.Witness F) ManySpend.Request
      ManySpend2.AspisPublication.Publication Bytes State Unit)
    (NU QA : Nat) (key : I → Fin NU → Key) (aux : I → Aux)
    (plan : Fin NU → I → PreparedWalletPlan) (xs : I → List TypedPublic)
    (cover : ∀ i, ∀ j, (rowDraw (MultiTable.protocols (rows i) j)).Covered D)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst, Function.Injective (fun j => (rows i j).publicInput))
    (hAvail : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j x k, k < 8 → (rows i j).ready x k = avail k)
    (hCalls : ∀ i ∈ Phi.weights.map Prod.fst, CallsBelow n (forget realKDF (p i)))
    (hx : ∀ u, ∀ i ∈ Phi.weights.map Prod.fst,
      restoreRows (plan u i) ((plan u i).salts.map (R0P.nullifierHash (key i u))) = xs i)
    (hTag : ∀ u, ∀ i ∈ Phi.weights.map Prod.fst,
      restoreProtocols eg tg g4 (plan u i) ((plan u i).salts.map (R0P.nullifierHash (key i u))) =
        (⟨m i, MultiTable.protocols (rows i)⟩ : ProtSig))
    (hAdmit : ∀ u, ∀ i ∈ Phi.weights.map Prod.fst, ∀ r,
      preparedAdmit (plan u i) ((plan u i).salts.map (R0P.nullifierHash (key i u))) r = true ↔
        Allowed (schedulePolicy (rows i) (fixedEntry (m i) (hm i))) r)
    (hDriver : ∀ u, ∀ i ∈ Phi.weights.map Prod.fst,
      OwnDriver.compile (MW := ManySpend.Witness F) tagFn (fun _ _ => ()) (ownDrv (xs i) (aux i)) pubOfFn admFn
        (OwnDriver.pageWrapPublic rngCap aC ioOk ioNext
          (preparedPageRoute (plan u i) ((plan u i).salts.map (R0P.nullifierHash (key i u))))
          (drv (xs i) (aux i)) 0 u0) () 0 = p i)
    (hWithin : ∀ i ∈ Phi.weights.map Prod.fst, OwnDriver.Within (ownDrv (xs i) (aux i)) (drv (xs i) (aux i)) QA)
    (hHon : ∀ i ∈ Phi.weights.map Prod.fst, ∀ c : (↥dom → State) × ROMCoins D n,
      ∀ w ∈ ((witnessPacket RP Env x0 (p i) v ()).1.2).filterMap AspisRREnv.realSourceParser.parse,
        ∃ j : Fin NU, ∃ salt : Key, w.nullifier = R0P.nullifierHash (key i j) salt)
    (hOuter : ∀ u, KeyUniformIndep Phi (fun i => key i u) (fun i => (plan u i, aux i)))
    (hROM : ∀ u, KDFRandomOracle (Law.sigmaD Phi (fun _ => common))
      (fun z => key z.1 u) (fun z => ((plan u z.1, aux z.1), z.2)) A_probe)
    (hCR : (Law.sigmaD Phi (fun _ => common)).mass (fun z =>
      packetCollision (fun _ : Unit => RP.base) (ManySpend.RplPrem.toInput parse)
        dec interp hok coins ((List.finRange NU).map (key z.1)) ()
        (witnessPacket RP Env x0 (p z.1) v ())) ≤ epsP2Coll (QA + 100)) :
    (Law.sigmaD Phi L).mass (fun z =>
      originalWitnessTest (RP z.1) (Env z.1) (ManySpend.RplPrem.toInput parse)
        dec interp hok coins () x0 (p z.1) z.2) ≤
      (epsB4 NU (QA + 100) + epsP2Coll (QA + 100)) +
      (Law.sigmaD Phi L).mass (fun z =>
        campaignEscapes (RP z.1) (Env z.1) () (forget realKDF (p z.1)) dom
          { z.2 with oracle := fixedOutside dom outside z.2.oracle })
```

### 3.4 Complete current statement #4: `AspisE2E.F2Morning.Probe.observe_escape_bound_sigmaD`

Source: `proofs/end-to-end/f2-restate/F2MorningObserveEscapeBound.lean:195-270`. Under `contents_exact`, `htz`, `hc : b.calls ≤ 2 ^ 20`, `hdistinct`, `hreturned`, `hwt`, `het`, `hmu`, `hnu`, `hC` (`OwnInClass`), `hdom` (`idxTableCarrier ⊆ dom`), and any oracle patch `replace` agreeing with `d.oracle` on `dom`, it bounds the joint `Law.sigmaD Phi (drawLaw ...)` mass of `campaignEscapes` on the exact `observe` campaign by:

```lean
((1 : ℚ) / 10 ^ 5) *
  ((((b.work + 1526 * b.calls : Nat) : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ)) / (2 : ℚ) ^ 100)
```

### 3.5 Unpacked F2 structures and callbacks

- `Law α` and `Law.sigmaD Phi L`: finite rational probability laws and their dependent product over `Σ i, D i`.
- `KeyUniformIndep law key aux` (`E2EWitnessHardnessN1.lean:94-101`): `∀ k a, law.mass (key = k ∧ aux = a) = (1 / p ^ 8) * law.mass (aux = a)` where `p = 2 ^ 31 - 1`.
- `KDFRandomOracle law key aux A` (`F2WitnessIdeal.lean:119-122`): under `KeyUniformIndep`, if the ideal uniform-key uniform-oracle win rate of `QAlg` `A` is at most `ε` for every `a`, then `law.mass (A.output key aux = key) ≤ ε`.
- `Poseidon2CR4Bound prob N epsP2Coll found` (`E2EWitnessHardnessN1.lean:149-153`): monotonicity of `prob`, `found → GlobalPoseidon2Collision ∨ HasNullifierCollision`, and `prob found ≤ 3 * N ^ 2 / (2 * p ^ 8)`.
- `OwnDriver` and `OwnDriver.Within ownDrv drv QA` (`F2MorningCountedDriver.lean:96-175`): syntax tree exposing explicit `.derive` KDF calls alongside SHA-256 `.ask` calls, capping all-branch KDF queries at `QA`.
- `PreparedWalletPlan` and `WalletBuilderAux dom n A`: keeps `(PreparedWalletPlan × A) × ((↥dom → State) × (Fin n → PC50))`, projecting only simulator coins and dropping simulator `realCoins` and `rowTapes` (blocked from recovering `realCoins` by `AspisE2E.F2Average.Sim.no_builder_read`).
- `E2EPoolTerminalRedirect` (`E2EPoolRRBridge.lean:275-315`): holds when some `t ∈ calls` commits under `oracleTerminalHost dc lc H`, decodes `inputs`, matches an `OracleTerminalVerifierCall` and a logged verdict in `fnLog`, parses outside `honestBook`, and shares a nullifier with a delivered statement in `honestBook`.
- `originalWitnessTest`, `witnessPacket`, `packetCollision`, `campaignEscapes`: run `witnessAdversaryFirst` in the simulated world and test `WitnessWinAnyX` on `RelS`, `RunNullifierCollision ∨ resultLearned`, and raw SHA-256 reads escaping `dom`.

### 3.6 Track F2 hypothesis classification table

| Atomic hypothesis | Headline(s) | Class | Status and citation | Lane / next action |
|---|---|---|---|---|
| `contents_exact`, `reserve72`, `hco`, `htz`, `hrange`, `sortTotal`, `sortAdopted`, `dedupTotal`, `dedupAdopted`, `intoIter`, `zRow`, `hrev`, `htry_arr`, `guard2`, `hRevSpec`, `wrap32`, `wrap64`, `row32`, `row64`, `hasref32`, `hAlloc57`, `halloc`, `havail8`, `ContractAny`, `ContractReserve` | `pool_browser`, `pool_discrepancy_shared_margin`, `observe_escape_bound_sigmaD` (`contents_exact`, `htz`) | `R` | Adopted Rust stdlib, prover, and verifier rows (`F2F3-PLAN.md` §4.2, `A6`, `A7`) | Adopted; retain in composed theorem |
| `hHon` (handed nullifiers derive from `key i j`) | `abstract_chronological_witness_bound` | `D` for `observe` (`observe_common_hHon`); `O-ref` abstractly | Discharged for compiled `sched` with `≤ 2 ^ 20` rows | Connect concrete browser schedule cleanly without OOM |
| `hx`, `hTag`, `hAdmit`, `hDriver`, `hAvail` | `abstract_chronological_witness_bound` | `D` for `observe` (`observe_common_hOut_core`, `observe_traceMask_hAvail/hDriver`); `O-ref` for deployed browser | Discharged for `observe`; browser-to-`OwnDriver` link open | F2 browser/wallet refinement lane |
| `hOuter : KeyUniformIndep Phi key (plan, aux)` | `pool_browser`, `pool_discrepancy_shared_margin`, `abstract_chronological_witness_bound` | `S` (at KDF boundary) + `O-prob` (composition into browser law) | **HKDF-SHA256 PRF key independence adopted 13 December 2026** | `gm-e2eassume` authors the named HKDF-SHA256 PRF Lean statement; discharge `hOuter` from it on the browser law |
| `hROM : KDFRandomOracle ...` | `pool_browser`, `pool_discrepancy_shared_margin`, `abstract_chronological_witness_bound` | `S` (10 December Q3 / N1) | Caveat: `postChallengeProbe` embeds concrete `R0P.poseidonPermutation` outside KDF queries (`no_node_program_over_kdf`) | Width-16 Poseidon2 query-counting lane (Census Obligation 6) |
| `hCR` (`Poseidon2CR4Bound` in `pool_browser` / `pool_discrepancy_shared_margin`; `packetCollision ≤ epsP2Coll (QA + 100)` in `abstract_chronological_witness_bound`) | All F2 witness/Pool headlines | `S` (10 December N1 part 2) + `O-prob` on `QA + 100` | `abstract_chronological_witness_bound` counts `QA + 100`, omitting the extractor's 8,000 non-KDF permutation calls | Width-16 Poseidon2 query-counting lane (`N_P = Q_P + 8064 k + c_h n + c_d d`) |
| `hReal : cands = RD.realCands raux actual` | `pool_browser`, `pool_discrepancy_shared_margin` | `O-ref` (**obstructed** for `WalletBuilderAux`) | Blocked by `Sim.no_builder_read` when projecting to `WalletBuilderAux` | Replace `WalletBuilderAux` path with common-tape `abstract_chronological_witness_bound` + `observe_escape_bound_sigmaD` (fixing the 7.37 GiB specialisation OOM behind an abstract row spec) |
| `hWithin : OwnDriver.Within ... QA`, `hadv`, `hext` | `abstract_chronological_witness_bound`, `pool_browser`, `pool_discrepancy_shared_margin` | `O-other` / `O-prob` | Requires KDF-explicit `OwnDriver` (cannot derive from SHA-only `OwnCampaign`, `F2Count.no_campaign_bound`) | Unify width-16 Poseidon2 + SHA adversary model with F1 |
| `campaignEscapes` additive term | `abstract_chronological_witness_bound` | `D` separately (`observe_escape_bound_sigmaD`); `O-other` for composition | Concrete specialisation OOM'd at 7.37 GiB; not yet absorbed into Pool headline | Abstract-row composition into `pool_browser` / `pool_discrepancy_shared_margin` |
| `Phi.mass (Provider.bad ...)` and zero-row `abort` mass | `pool_discrepancy_shared_margin`, `pool_browser` | `O-prob` | Unbounded residual unless `Provider.bad` is bounded below `Provider.margin + walletMargin b` | Discharge via HKDF-PRF + browser schedule readiness |
| `wc : WalletStoreContractLive`, `hseen0`, `havBelow`, `havFail`, `hinitEmpty`, `hinit_sim` | `pool_browser`, `pool_discrepancy_shared_margin` | `O-ref` / `O-other` | Wallet nonce-store state refinement and parameter bounds | Wallet refinement lane |
| `hdistinct`, `hm_len`, `OwnInClass`, `hdom`, `hok : InterpOK interp`, `hw`, `hs`, `hc`, `hc1`, `hQP`, `hne`, `hNH` | All F2 headlines | `O-other` | `hdistinct` excludes repeated public inputs (`R1FbFinal` fallback table available); `hok` has no running-time bound (`C12`) | Switch to `R1FbFinal` for non-injective tables; keep F1+F2 across statistical H1 |
| `OracleTerminalVerifierCall` + `fnLog` alignment inside `E2EPoolTerminalRedirect` | `pool_browser`, `pool_discrepancy_shared_margin` | `O-other` | Bakes `C6` alignment and `C7` `oracleTerminalHost` into the redirect event | Align with F1 concrete transaction trace in composed experiment |
| Aided extraction without `ownBook` (`M-F2-9`), unspent honest-note theft (`M-F2-8`), payout/destination binding (`M-F2-7`), chain-adaptive honest users (`M-F2-2`), joint non-vacuity (`M-F2-4`) | Absent from current F2 headlines | `O-ref` / `O-other` | Required for composed F1+F2 soundness | Dedicated F2 / composition lanes (Census Obligations 5, 7, 11) |

---

## 4. Audit and contradiction of `archive/codex/f16-g1-codex-20261211`

The 13 December census flagged `archive/codex/f16-g1-codex-20261211`'s tip theorem `AspisE2E.PortH.RuntimeNP.rich_funds_gap_of_actual_reached` (`E2EHarvestNativeReachedVerifier.lean:1033-1102`) as jointly unsatisfiable because it couples `hK : AspisContracts.RuntimeSha256Value.digest K` for a single physical oracle `K` with `verAgree : ∀ H, ActualVerifierOnPlan dc lc K H pool (ts H) (plan H)`, which forces `H q = K q` on every reached verifier SHA-256 query `q` across all `H : Oracle`.

We confirmed this obstruction and proved it directly in `proofs/end-to-end/E2EHarvestReachedVerifierObstruction.lean` in two forms:

1. **Fixed call / CPI (`not_all_oracles_cpiVerifierSdkAgreeAt`, `not_all_oracles_actualInvocationVerifierAt`)**: for any fixed verifier CPI `(ix', infos')` reaching at least one SHA-256 query `q ∈ cpiReachedVerifierQueries dc lc K ix' infos'`, `∀ H, CpiVerifierSdkAgreeAt dc lc K H ix' infos'` implies `∀ H, H q = K q`, which contradicts `not_all_oracles_verifierQueryAgree K q`. Consequently, for any fixed committed terminal root `(e, env)` whose `processTraceAt7S solanaSpec` trace logs a verifier reply reaching at least one SHA-256 query, `¬ ∀ H, ActualInvocationVerifierAt dc lc K H pool e env`.
2. **Adaptive `H`-dependent trace (`actualVerifier_contradiction_at_flipped_oracle`)**: even when `e H` and `env H` vary adaptively with `H` (matching `ts H` and `plan H` in `rich_funds_gap_of_actual_reached`), defining the pointwise-flipped oracle `flipOracle K` (which satisfies `flipOracle K q ≠ K q` for every `q : Bytes`) forces every logged verifier CPI reply at `H = flipOracle K` to make zero reached SHA-256 queries; any reached query `q ∈ cpiReachedVerifierQueries dc lc K ix' infos'` derives `False`.

Because of this contradiction, `rich_funds_gap_of_actual_reached` and the `OpStreamActualProjection` / `Actual*OnPlan` wrapper stack from `archive/codex/f16-g1-codex-20261211` are not carried onto `e2e-sound`. Only the sound single-world per-CPI reached-verifier transport lemmas (`digCodeParts`, `verifierQueryProgram`, `reachedVerifierQueries_length_le`, `snapshotAccepted_of_concrete_reached_verifier`, `oracle_reply_of_concrete_reached_verifier`, and `not_all_oracles_verifierQueryAgree`) are carried in `E2EHarvestReachedVerifierObstruction.lean`.

---

## 5. Open pinned-build evidence: `AspisE2E.ReleaseIds.ReturnedIds`

On the frozen HVZK pin `1b85fbcc301`, `AspisX1.r1_pool_adapter.pool_program_id` and `AspisX1.r1_pool_adapter.registry_program_id` are opaque Aeneas externals (`proofs/extracted/relayer-base/verifier/src/AspisX1/FunsExternal.lean:212, 216`). In `rich_funds_recorded` on `e2e-sound`, every logged verifier CPI reply in every committed Pool root is unconditionally proved to satisfy `∃ p reg, ReleaseIds.Binds p reg ∧ ReleaseIds.AtSnapshot dc lc infos' p reg`, tying those two opaque externals to what every successful call authenticates, together with the implication:

```lean
AspisE2E.ReleaseIds.ReturnedIds →
  AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
  AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId
```

where `ReturnedIds := ∀ p r, Binds p r → p = poolId ∧ r = registryId`, `poolId` encodes `FWWkFSxs9ZnbxLaqEmvCZYRRE9SZT9SJWV2tDADYr15t` (`d793180e...`), and `registryId` encodes `9pWwAc...` (`8309a3c9...`). `ReturnedIds` is kept outside any hypothesis structure as a separate open pinned-build item: `proofs/end-to-end/check_verifier_ids.py` statically checks that both pinned verifier SBF ELFs (`v0` and `v3`) embed those exact 32-byte literals once in `.rodata` and match `crates/aspis-wallet/src/bin/setup_sol.rs`, `build/programs/build-programs*.sh`, and `E2EHarvestSnapshotIds.lean`, whereas the semantic link between the opaque Aeneas axioms and the compiled ELF `.rodata` bytes remains part of the SBF compiler and pinned-build trust boundary.

---

## 6. Single-file compilation and axiom audit receipts

All checks below ran on a dedicated Linux x86_64 build host with Lean 4.36.0-rc2 (`b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`), single-threaded (`-j1`, `-M7000`, `-DElab.async=false`), one Lean process at a time inside a cgroup scope (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `CPUQuota=150%`, `nice -n 19`), strictly against ONE pinned HVZK object set (the 10,335-module `1b85fbcc301` base replay plus the 617-module `1b85fbcc301` F1 harvest overlay; zero pre-`1b85fbcc301` objects on `LEAN_PATH`). Across all 457 compiled overlay modules (455 F2 headline closure modules plus the two new/modified F1 modules), every module exited with code 0, aggregate individual wall time was 1,875.37 s, maximum peak RSS was 6,646,704 KiB (6.34 GiB), and total swaps were 0. A joint import check (`JointImportSmoke`, importing `E2EHarvestRichRecorded`, `E2EHarvestReachedVerifierObstruction`, `F2AverageBrowserPool`, `F2AverageInstallResidual`, `F2MorningAbstractChronological`, and `F2MorningObserveEscapeBound` together) exited with code 0 in 2.84 s (peak RSS 6,828,992 KiB, 0 swaps). Zero audited declarations contain `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`.

| Target module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (prefix) | Headline `#print axioms` |
|---|---:|---:|---:|---:|---|---|
| `E2EHarvestReachedVerifierObstruction` | 0 | 4.79 | 5,235,036 | 0 | `c286ab3f93543b43` | `not_all_oracles_verifierQueryAgree`: 0; `actualVerifier_contradiction_at_flipped_oracle`: 81 (0 forbidden) |
| `E2EHarvestRichRecorded` | 0 | 4.50 | 5,280,960 | 0 | `389c387634bd177d` | `rich_funds_recorded`: 89 (0 forbidden; includes opaque `pool_program_id`, `registry_program_id`) |
| `E2EPoolRRBridge` | 0 | 8.04 | 5,931,160 | 0 | `5925d9b9b25109d1` | `e2e_pool_redirect_mass_le`: 62 (0 forbidden) |
| `AspisRRPageOut3Final7` | 0 | 18.77 | 6,168,972 | 0 | `a17980550014b94c` | `redirect_resistance_wallet7_averaged_public_aux`: 44 (0 forbidden) |
| `AspisRRPageOut3Contract` | 0 | 6.63 | 6,089,740 | 0 | `80ccd86427e34a09` | `redirect_resistance_wallet7_contract_averaged_public_aux`: 44 (0 forbidden) |
| `F2MorningObserveEscapeBound` | 0 | 5.76 | 6,407,092 | 0 | `9eecb26c6a225694` | `observe_escape_bound_sigmaD`: 29 (0 forbidden) |
| `F2AverageInstallResidual` | 0 | 4.34 | 6,611,440 | 0 | `0b12686a60c3d92d` | `pool_discrepancy_shared_margin`: 87 (0 forbidden) |
| `F2AverageBrowserPool` | 0 | 4.54 | 6,610,824 | 0 | `d980195b87f3b8bc` | `pool_browser`: 87; `empty_browser`: 13 (0 forbidden) |
| `F2MorningAbstractChronological` | 0 | 3.19 | 6,602,428 | 0 | `b0b98e5b36bde6b0` | `abstract_chronological_witness_bound`: 13 (0 forbidden) |
| Joint import check (F1 + 4 F2 headlines + obstruction) | 0 | 2.84 | 6,828,992 | 0 | `f4b266a78f1cba1b` | All six headline declarations typecheck in one Lean environment |

---

## 7. Theorem A: no unearned payout (native SOL, attacker only)

Status: **PROVED AND COMPILED** across four new modules (`proofs/end-to-end/E2ETheoremAStatement.lean`, `E2ETheoremAPayoutBinding.lean`, `E2ETheoremAShaAccounting.lean`, `E2ETheoremA.lean`) on branch `e2e-thmA` against the frozen HVZK release pin (`1b85fbcc301`), with zero `sorry`, zero `native_decide`, zero custom axioms, and zero modifications to any existing F1 harvest module.

### 7.1 Scope, exact Lean statement, and before/after progress

Theorem A covers soundness only for native SOL vaults with an unaided attacker (no honest users in flight) on the frozen HVZK release pin (`1b85fbcc301`). Because the covered code sits on the HVZK pin rather than the later Faerie Gold fix, duplicate-salt notes remain in scope of the covered code: an attacker can create fake payments that cannot be spent, while Theorem A bounds unearned payouts and double-spending of notes.

Sources:
- Statement and failure events: `proofs/end-to-end/E2ETheoremAStatement.lean` (`BoundNativePayoutWitness`, `AllTerminalAnchorsInRootHistory`, `TheoremABadCore`, `TheoremABad`, `TheoremACoreStatement`, `TheoremAStatement`).
- Payout binding (census M-F2-7), root-history membership, and same-note double-spend reduction: `proofs/end-to-end/E2ETheoremAPayoutBinding.lean` (`validate_request_full_extract`, `load_terminal_inputs_full_extract`, `payout_binding_of_debit`, `unauthenticated_root_history_imp_badExtract`, `spentNotes_nodup_of_no_p2coll`, `same_note_double_spend_imp_p2coll`).
- Shared SHA-256 query accounting (census E2E-ASSEMBLY finding 4 / C9): `proofs/end-to-end/E2ETheoremAShaAccounting.lean` (`campaign_sha_exact_breakdown`, `replay_adversary_budget_of_shared_counter`, `shared_sha_budget_of_decomposed`, `badExtract_bound_final_of_shared_sha`, `badExtract_bound_d4_of_shared_sha`).
- Assembled headlines: `proofs/end-to-end/E2ETheoremA.lean` (`unearned_native_payout_imp_badExtract`, `theoremA_core`, `theoremA`, `theoremA_decomposed_sha`).

For any adaptive interactive campaign `(select, step, n, state)` driven by `canonicalShaCampaign dc lc select step n state []` and compiled via `replayAdversary`:
- The single shared SHA-256 query counter `(eval H driver).1.length ≤ Q` covers the adversary's own direct SHA-256 queries (`ownQ`), the Pool's SHA-256 queries on adversary-chosen inputs (`poolQ ≤ 2 * kP`, covering `markerSeed` and `requireDelivery`), and the verifier's SHA-256 queries (`verQ ≤ 1585 * kV`), with exact additive identity `(eval H driver).1.length = ownQ + poolQ + verQ` proved in `campaign_sha_exact_breakdown`.
- The submission counter `((eval H driver).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ k` (with `1 ≤ k`) bounds the verifier invocations reached across the campaign.
- The failure event `TheoremABadCore` is the disjunction of three events at sample `(H, coins)`:
  1. `UnearnedNativePayout`: some committed instruction root in `ts H` debits a tracked native SOL vault without an extracted valid spend witness `(decoded, w)` satisfying `BoundNativePayoutWitness` (exact M-F2-7 binding of physical destination account, withdrawal amount, fee payout account, fee amount, exact vault debit, integer balance `< 2^30`, Pool program ID, master pool address, deployment domain, asset ID, retained checkpoint anchor root, and nullifier to the statement `decoded` accepted by the verifier and `SpendRelation.Rspend decoded w`).
  2. `UnauthenticatedRootHistory`: some cleanly initialized master (`PathLedger`) observed on `ts H` has a committed terminal spend whose `anchor_root` is missing from the Pool's historical checkpoint table `L.ckTable` or whose projected terminal event lacks an extracted valid `SpendRelationCore` witness.
  3. `DuplicateNullifier`: some master `m` has duplicate committed nullifiers (`¬ (committedNullifiersForMaster pool m (ts H)).Nodup`).
- The full failure event `TheoremABad` adds `SameNoteDoubleSpend`: on some cleanly initialized master `PathLedger`, two distinct committed spends consume the same note commitment (`¬ (spentNotesList (L.events ...) (extWOf ...)).Nodup`).

Theorem A concludes deterministically at every oracle `H` that every master's committed nullifiers are duplicate-free, every tracked native SOL vault preserves `NativeVaultShape` and `rentMin`, and every logged verifier CPI reply in every committed Pool root binds `r1_pool_adapter.pool_program_id` and `registry_program_id` (and the concrete pinned IDs under `ReleaseIds.ReturnedIds`). Probabilistically, on `campaignMass (domV D d adv k) g`:
- `theoremA_core` (zero Poseidon2 assumption) bounds `TheoremABadCore` by both `((Q : ℚ) + k) / 2^100 + BinCombinedMerkleCollision.kappa (Q + k * 1111)` (matching `AspisBlitzRustClean.rust_campaign_soundness_final`, where `kappa N = 6 * N^2 / 2^256`) and `((Q : ℚ) + k) / 2^100` (matching `AspisE2E.Verifier.rust_campaign_soundness_strict_d4`).
- `theoremA` bounds `TheoremABad` by both `((Q : ℚ) + k) / 2^100 + BinCombinedMerkleCollision.kappa (Q + k * 1111) + epsP2Coll Q_P_tot` and `((Q : ℚ) + k) / 2^100 + epsP2Coll Q_P_tot`.
- `theoremA_decomposed_sha` discharges the shared SHA-256 budget directly from separate caps `(Q_own, kP, kV)` by setting `Q := Q_own + 2 * kP + 1585 * kV`.

Before/after obligations closed on `e2e-thmA`:
1. **Payout binding (census M-F2-7)**:
   - *Before* (`E2EHarvestRichRecorded.rich_funds_recorded` / `E2EAsmGlue.NativeVaultBadE2E`): backed only the debited unit amount `dw.2` without binding the physical destination account, fee payout account, Pool program ID, master pool address, deployment domain, asset ID, or checkpoint anchor root to the verifier-accepted statement `decoded`.
   - *After* (`E2ETheoremAPayoutBinding.payout_binding_of_debit`, `E2ETheoremA.theoremA`): proves `BoundNativePayoutWitness` directly from `AspisX2` (`load_terminal_inputs_v1`, `validate_pair_forest_request_accounts_v1`, `terminal_debit_paid`) and `AspisX1` (`pool_encode_verifier_decode_eq`, `decoded_coreAgree`, `emitted_withdrawal_decoded_eq`, `not_rustFails_extracts_valid`).
2. **Pool-side SHA-256 accounting (census E2E-ASSEMBLY finding 4 / C9)**:
   - *Before* (`E2EAssembly.e2e_funds_theorem_native`): Pool-side SHA-256 queries on adversary-chosen inputs (`markerSeed` and `requireDelivery`) were excluded from `Q`.
   - *After* (`E2ETheoremAShaAccounting.campaign_sha_exact_breakdown`, `E2ETheoremA.theoremA`, `theoremA_decomposed_sha`): counted explicitly into the shared SHA-256 counter `Q` (`run.1.length = ownQ + poolQ + verQ`, `poolQ ≤ 2 * kP`, `verQ ≤ 1585 * kV`) and transported to `AspisBlitzRustClean.rust_campaign_soundness_final` and `AspisE2E.Verifier.rust_campaign_soundness_strict_d4`.
3. **Premises eliminated from Theorem A relative to `rich_funds_recorded`**:
   - `logged : Labelled.runtimeLogReturns` is not required by `theoremA_core` or `theoremA`.
   - `NoteCommitmentZeroPreimageBound` (`B2`) is not required by `theoremA_core` or `theoremA` (`spentNotes_nodup_of_no_p2coll` needs only `Poseidon2CR3Bound`, and `theoremA_core` needs no Poseidon2 assumption).
   - `hChunks : poolChunksM31_12` is not required by `theoremA_core` or `theoremA`.
   - The `attemptPeak` quadratic room condition `(T ≤ 2^100 → (T + W)^2 ≤ 2^140 * T)` is absent from `theoremA_core` and `theoremA`.

### 7.2 Premise classification table (Theorem A)

Every premise of `theoremA_core` and `theoremA` is explicit as a binder; no premise is moved into a new structure.

| Atomic premise | Applies to | Class | Status and citation | Planned disposition |
|---|---|---|---|---|
| `ContractAny`, `ContractReserve`, `borrow`, `deref` | Core + Full | `R` | Adopted verifier and Pool SDK rows (`A5`, `A7`) | Adopted; retained |
| `rows : DoubleSpendRowsE2E` (28 SDK, CPI, frame, borrow, lamport, owner rows; 4 deployment identities) | Core + Full | `R` / `O-other` | Adopted `A3`, `A4`, `A6` (lifted across `H` via `rowsAtOracle`); deployment identities (`systemId`, `tokenId`, `hPoolNeSys`, `hPoolNeTok`) are structural | Adopted / structural |
| `preprocess13`, `FailedTransactionRow43`, `RuntimeFaithfulPool33S`, `RuntimePoolNestedOutcome15At7S`, `AtomPoolOwnerWrite`, `EntryOwner8`, `EntryData`, `EntryLamports`, `ClusterRentMinAt`, `WriteOwnAccountBoundsRow`, `ZeroAssignAtomRow`, `ZeroAssignCpiLog32`, `carrierFaithfulAt` | Inside `ConcreteTx` / `ConcreteRoot` | `R` | Adopted `A1`, `A2`, `A4`, `A6`, 10–11 December rows | Adopted; retained |
| `logged : runtimeLogReturns`, `hChunks : poolChunksM31_12`, `NoteCommitmentZeroPreimageBound` (`B2`) | Neither Core nor Full | `D` (eliminated) | Not required by `theoremA_core` or `theoremA` | Eliminated |
| `hProc : processAt7 ... = .ok (.Ok ())`, `RootSuccess` | Inside `ConcreteRoot.poolRoot` | `O-ref` | Open (`C1`): validator-to-translated-Pool correspondence | Owned by F1 validator-trace lane (`gm-e2etrace`) |
| `attr : OnReplies log (ReplyCell dc lc)` | Inside `ConcreteRoot.poolRoot` | `O-ref` | Open (`C7`): CPI return-data attribution from Pool log to `wrapperSetterReport` | Owned by F1 validator-trace lane (`gm-e2etrace`) |
| `hCreateVis : TerminalCreationCopyVisible` | Inside `ConcreteRoot.poolRoot` | `O-ref` | Open (terminal half of `C5` / G5) | Owned by F1 refinement lane |
| `balance : ∀ H nv t, committed → balanceFootprint system nv.vaultKey t` | Core + Full | `O-ref` | Open: preprocessing fee-payer lamports debit only System-owned accounts | Owned by F1 validator-trace lane |
| `coverage : ∀ H, receiptCoverage pool (ts H) ...` | Core + Full | `O-ref` | Open (`C6` / G1): causal link between committed on-chain terminals and the campaign stream | Owned by F1 validator-trace lane |
| `hShaBudget : ∀ H, (eval H driver).1.length ≤ Q` | Core + Full | `O-other` | Shared SHA-256 query budget covering adversary own queries, Pool SHA-256 queries (`≤ 2 * kP`), and verifier SHA-256 queries (`≤ 1585 * kV`); decomposed corollary proved in `theoremA_decomposed_sha` | Model resource budget |
| `hCallsBudget : ∀ H, sum verifierInvocations ≤ k`, `1 ≤ k` | Core + Full | `O-other` | Verifier invocation budget and non-zero submission regime | Model resource budget |
| `hSeq : ∀ H, Transactions13 (ts H) (before H) (after H)` | Core + Full | `O-other` | Structural transaction state threading | Structural chain-model interface |
| `hNatRent`, `hNatInit` | Core + Full | `O-other` | Tracked native vaults start Pool-owned and rent-funded at `before H` | Initial vault precondition |
| `hP2Coll : Poseidon2CR3Bound ... Q_P_tot epsP2Coll collFound` and `hReduceColl` | Full only (absent from Core) | `S` / `O-prob` | Adopted `B1` (`Poseidon2CR3Bound`) for same-note double-spend across distinct `(sk, salt)` | Retained as adopted `S` in Full; absent from Core |
| `ReleaseIds.ReturnedIds` (ELF `.rodata` bytes binding) | Conclusion implication (not a hypothesis) | `O-ref` | Pinned-build evidence (`check_verifier_ids.py` verifies both ELFs statically) | Pinned-build trust boundary |
| Aided honest users (`M-F2-9`), SPL vaults (`C8`), SBF compiler refinement (`D5`), extractor runtime (`C12`) | Out of scope for Theorem A | `O-other` | Explicitly excluded by Theorem A scope (native SOL, attacker only, translated Rust) | Subsequent theorems (Theorem B / SPL) |

### 7.3 Single-file compilation and axiom audit receipts (Theorem A)

All four modules compiled individually on a dedicated Linux x86_64 build host with Lean 4.36.0-rc2 (`b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`, `-j3`, `-M7000`, inside a cgroup scope with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`) against the single pinned `1b85fbcc301` HVZK object set (`e2e-sound` + `harvest-main71` + `mainreplay-20261210`). Zero declarations depend on `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`.

| Target module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (prefix) | Headline `#print axioms` |
|---|---:|---:|---:|---:|---|---|
| `E2ETheoremAStatement` | 0 | 2.07 | 5,263,552 | 0 | `22446498321f1f3c` | Definitions and `Prop` statements only (0 errors, 0 warnings) |
| `E2ETheoremAPayoutBinding` | 0 | 2.77 | 5,342,636 | 0 | `8459933657cacb9f` | `validate_request_full_extract`: 10; `load_terminal_inputs_full_extract`: 14; `payout_binding_of_debit`: 79; `unauthenticated_root_history_imp_badExtract`: 80; `spentNotes_nodup_of_no_p2coll`: 3; `same_note_double_spend_imp_p2coll`: 80 (0 forbidden) |
| `E2ETheoremAShaAccounting` | 0 | 1.92 | 5,267,568 | 0 | `adb19ae81145239b` | `campaign_sha_exact_breakdown`, `replay_adversary_budget_of_shared_counter`, `shared_sha_budget_of_decomposed`, `badExtract_bound_final_of_shared_sha`, `badExtract_bound_d4_of_shared_sha`: 59 each (0 forbidden) |
| `E2ETheoremA` | 0 | 2.32 | 5,304,780 | 0 | `2148753fa5c500d0` | `unearned_native_payout_imp_badExtract`, `theoremA_core`, `theoremA`, `theoremA_decomposed_sha`: 89 each (0 forbidden; includes opaque `pool_program_id`, `registry_program_id`) |
### 6.1 Unified-pin verification of merged `e2e-assume` and `e2e-trace` modules

All ten modules below plus the 14-module joint import check compiled individually against the single pinned `1b85fbcc301` HVZK object set (`-j3`, `-M7000`, `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, at most two Lean processes on the build host). Every module exited with code 0, zero swaps, and zero forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`).

| Target module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (prefix) | Headline `#print axioms` |
|---|---:|---:|---:|---:|---|---|
| `F2NonVacuity` | 0 | 1.74 | 5,054,956 | 0 | `10972fb4ed5677f7` | `uniformKey`, `uniformKey_unif`, `phased_premises_satisfiable`: 3 each (0 forbidden) |
| `E2EAdopted20261213` | 0 | 1.55 | 4,539,304 | 0 | `d85cf33cd3a80f25` | `runtimeLogReturnsFor_sat`/`_refutable`: 3; row/witness theorems: 4–7 (0 forbidden) |
| `E2EHKDFKeyIndependence` | 0 | 1.81 | 5,066,240 | 0 | `baad69af8d14501e` | All 6 exported theorems: 3 standard axioms only (0 forbidden) |
| `E2EHKDFChronological` | 0 | 3.07 | 6,612,812 | 0 | `0a95959c78b3cfd5` | `common_packet_bound_dep_of_hkdf_prf`: 3; `abstract_chronological_witness_bound_of_hkdf_prf`: 13 (0 forbidden) |
| `E2EHKDFPoolRedirect` | 0 | 3.49 | 6,592,208 | 0 | `cce7ca5d0b465919` | `pool_discrepancy_route_of_hkdf_prf`, `pool_discrepancy_shared_margin_of_hkdf_prf`: 87 each (0 forbidden) |
| `E2ESameHashAndClaimsBoxObstruction` | 0 | 1.71 | 4,739,352 | 0 | `0e045c034d4314b3` | Obstruction/satisfiability theorems: 3–4; parametric equivalences: 6–7; `claimsBoxOK_not_needed_for_verifier_rejection`: 19 (0 forbidden) |
| `E2EHarvestProposedRuntimeRows` | 0 | 2.87 | 5,331,860 | 0 | `18e47669371908d4` | Row witnesses: 4–8; `replyCell_of_cpiReturnDataAttributionRow`: 38; `terminalCreationCopyVisible_of_signedCopyCpiReadbackRow32`: 62; `concreteTx_of_adopted_and_proposed`: 89 (0 forbidden) |
| `E2EHarvestCampaignTrace` | 0 | 2.24 | 5,321,992 | 0 | `98a38b5bc684063e` | `vecOfSlice_slice`, `quadratic_room_of_linear_width`: 3; `campaignTxLog_transactions13`/`_receiptCoverage`/`_committed_thread_and_success`: 14; `campaignTxLog_attemptPeak_le_8064`/`_quadratic_room`: 66 (0 forbidden) |
| `E2EHarvestRichRecorded` (restated) | 0 | 2.21 | 5,293,444 | 0 | `c1818134b74f3e1b` | `rich_funds_recorded`: 89 (0 forbidden; includes opaque `pool_program_id`, `registry_program_id`) |
| `E2EHarvestNonVacuity` | 0 | 2.32 | 5,308,288 | 0 | `d172b7cbfa08c995` | `s0_native_vault_init`: 4; `threeRoundRunner_all_tx_preprocessing`: 15; `threeRound_work`: 59; `threeRound_trace_shape`: 66; `nonvacuity_rich_funds_recorded_three_round`: 89 (0 forbidden) |
| Joint import check (`JointTraceSmoke`: all 5 `e2e-assume` + 4 `e2e-trace` + obstruction + 4 F2 headlines) | 0 | 2.82 | 6,832,496 | 0 | `2fcaff8ee3e925ac` | All 14 modules typecheck together in one Lean environment on `1b85fbcc301` |

---

## 8. Theorem A2: no unearned payout on the campaign-generated validator trace

Status: **PROVED AND COMPILED** on branch `e2e-thmA2` across two new modules (`proofs/end-to-end/E2ETheoremA2.lean` and `proofs/end-to-end/E2ETheoremA2NonVacuity.lean`) together with all nine merged F1 trace and Theorem A modules compiled individually in dependency order against the single pinned HVZK release object set (`1b85fbcc301`). Zero `sorry`, zero `native_decide`, zero custom axioms, and zero compiler warnings. The original `theoremA_core`, `theoremA`, and `theoremA_decomposed_sha` in `proofs/end-to-end/E2ETheoremA.lean` remain untouched.

Theorem A2 keeps the exact scope and conclusions of Theorem A: soundness only, native SOL vaults only, unaided attacker (no honest users in flight), on the frozen HVZK release pin (`1b85fbcc301`). Because the covered code sits on the HVZK pin rather than the later Faerie Gold fix, duplicate-salt notes remain in scope of the covered code: an attacker can create fake payments that cannot be spent, while Theorem A2 bounds unearned or unbound native SOL payouts (M-F2-7), unauthenticated root history, duplicate nullifiers, and same-note double spends.

### 8.1 Complete current statement (`AspisE2E.TheoremA.theoremA2`)

Source: `proofs/end-to-end/E2ETheoremA2.lean` (`TheoremA2CoreStatement`, `TheoremA2Statement`, `theoremA2_core`, `theoremA2`, `theoremA2_decomposed_sha`).

```lean
def TheoremA2Statement {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (n : Nat) (state : S) (padding : EntryContext)
    (Q k : Nat)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (initialState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (natives : List NativeVaultSpec)
    (Q_P_tot : Nat) (collFound : CampaignSample → Prop)
    (g : Bytes → State) : Prop :=
  let driver := canonicalShaCampaign dc lc select step n state []
  let contexts := receiptContexts (R := Unit) dc lc padding
  let adv := replayAdversary (project driver contexts) padding
  let projectTx := campaignTxLog pool runner initialState
  let ts := fun H => visibleTransactions projectTx (eval H driver).2
  let after := fun H => campaignFinalState pool runner initialState ((eval H driver).2.map ShaFrame.visible)
  -- Verifier allocator row (adopted R) and positive submission budget.
  AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact →
  1 ≤ k →
  -- Shared SHA-256 query budget (own + Pool + verifier ≤ Q) and verifier invocation budget (≤ k).
  (∀ H, (eval H driver).1.length ≤ Q) →
  (∀ H, ((eval H driver).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ k) →
  -- Owner-adopted per-transaction and per-root runtime rows (no Thread21, no RootSuccess,
  -- no receiptCoverage, and none of the four proposed runtime rows).
  (∀ H, ∀ t ∈ ts H, AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports natives
    rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H) t) →
  -- Four Solana runtime and trusted-toolchain rows (ADOPTED 13 Dec 2026; rows 3–4 = trusted toolchain boundary):
  (∀ H, ∀ t ∈ ts H, t.1.committed = true →
    PreprocessFeePayerOwnerRow system t.1) →
  (∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    AgaveExecutesPoolEntrypointRow pool (rootEnv H r) r) →
  (∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
    ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
      OnReplies log (CpiReturnDataAttributionRow dc lc)) →
  (∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
    ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
      SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost r.pre log) →
  -- Initial native vault preconditions at oracle-independent `initialState`.
  (∀ nv ∈ natives, 0 < nv.rentMin) →
  (∀ nv ∈ natives, AspisRefine.NativeSol.NativeVaultShape pool (initialState nv.vaultKey) ∧
    nv.rentMin ≤ (initialState nv.vaultKey).copied_lamports.val) →
  -- Adopted Poseidon2 collision resistance (B1) for same-note double-spend across distinct `(sk, salt)`.
  Poseidon2CR3Bound (campaignMassPair (domV D d adv k) g) Q_P_tot epsP2Coll collFound →
  (∀ H coins
    (L : Reached.PathLedger D d adv k dc lc cellBytes1 pool token system (cellBytes1 ∘ dc) cellLamports H),
    (∃ pre, ts H = pre ++ (L.initTx :: L.rest)) →
    SeqPoseidon2Collision (L.events ContractAny borrow deref H)
      (extWOf D d adv k (L.events ContractAny borrow deref) H coins) →
    collFound (H, coins)) →
  -- Conclusions:
  (∀ H, ∀ m : solana_pubkey.Pubkey,
    (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup) ∧
  (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
    nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
  (∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ env ix accounts sg b a ok body log,
      r = .call ix accounts sg b a ok body → ix.program_id = pool →
      processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
      OnReplies log (fun _ infos' _ =>
        (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
        (AspisE2E.ReleaseIds.ReturnedIds →
          AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
          AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId))) ∧
  campaignMass (domV D d adv k) g
    (TheoremABad D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports ts natives) ≤
    ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
    BinCombinedMerkleCollision.kappa (Q + k * 1111) +
    epsP2Coll Q_P_tot ∧
  campaignMass (domV D d adv k) g
    (TheoremABad D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports ts natives) ≤
    ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
    epsP2Coll Q_P_tot
```

Companion headlines proved in `proofs/end-to-end/E2ETheoremA2.lean`:
- `theoremA2_core`: proves `TheoremA2CoreStatement`, dropping `Poseidon2CR3Bound` and `hReduceColl` altogether and bounding `TheoremABadCore` (`UnearnedNativePayout ∨ UnauthenticatedRootHistory ∨ DuplicateNullifier`) by both `(Q + k) / 2^100 + kappa (Q + k * 1111)` and `(Q + k) / 2^100`.
- `theoremA2`: proves `TheoremA2Statement` above.
- `theoremA2_decomposed_sha`: discharges the shared SHA-256 budget `(eval H driver).1.length ≤ Q` from separate caps `(Q_own, kP, kV)` by setting `Q := Q_own + 2 * kP + 1585 * kV` via `shared_sha_budget_of_decomposed`.

### 8.2 Premise count versus Theorem A and full premise classification

**Before/after changes from Theorem A (`E2ETheoremA`) to Theorem A2 (`E2ETheoremA2`)**:
- **Open `O-ref` hypotheses**: **6 → 0** (after the 13 December 2026 owner adoption). Two open `O-ref` premises disappear and are proved by construction (`hCov : receiptCoverage` via `campaignTxLog_receiptCoverage`, and `RootSuccess` via `campaignTxLog_committed_thread_and_success`). The remaining four (`balanceFootprint`, `hProc`, `ReplyCell`, and `TerminalCreationCopyVisible`) are reduced to the four rows in Section 2.4 (`PreprocessFeePayerOwnerRow`, `AgaveExecutesPoolEntrypointRow`, `CpiReturnDataAttributionRow`, `SignedCopyCpiReadbackRow32`, all **adopted `R` on 13 December 2026**, with rows 3–4 forming the trusted toolchain boundary), with all Aspis Pool and verifier logic (`natives` exclusion, `pair_forest` terminal preparation prefix, `PaymentMagic`, and `wrapperSetterReport`) proved from `AspisX1` and `AspisX2`.
- **Structural `O-other` hypotheses**: **2 removed by construction** (`hSeq : Transactions13` proved by `campaignTxLog_transactions13`, and `Thread21` proved by `campaignTxLog_committed_thread_and_success`), together with three unconstrained trace parameters (`projectTx`, `before`, `after`) replaced by one oracle-independent `initialState : PhysicalAccountState`, one purely operational `runner : CampaignValidatorRunner pool` (zero `Prop` fields, typed with `NonPoolBody pool`), and `rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7`. `hNatInit` no longer quantifies over `H`. (Note: F-5 shows that starting at `initialState` makes `UnauthenticatedRootHistory` and `SameNoteDoubleSpend` vacuous on pre-existing masters; repaired in `E2ETheoremA3.lean`, Section 11.3.)
- **Adopted `R` rows**: `ContractAny`, `ContractReserve`, `borrow`, `deref`, `rows : DoubleSpendRowsE2E`, `AdoptedTxRows`, plus the four 13 December rows (`PreprocessFeePayerOwnerRow`, `SignedCopyCpiReadbackRow32`, `CpiReturnDataAttributionRow`, `AgaveExecutesPoolEntrypointRow`). As in Theorem A, `runtimeLogReturns` and `poolChunksM31_12` are not required.
- **Adopted `S` and `O-prob` hypotheses**: unchanged from Theorem A (**0** in `theoremA2_core`; **1** adopted `S` `Poseidon2CR3Bound` plus **1** `hReduceColl` bridge in full `theoremA2`). As in Theorem A, `NoteCommitmentZeroPreimageBound` (`B2`) and the `attemptPeak` quadratic side condition are not required.

| Atomic premise | Applies to | Class | Status and citation | Change vs Theorem A |
|---|---|---|---|---|
| `ContractAny`, `ContractReserve`, `borrow`, `deref` | Core + Full | `R` | Adopted verifier and Pool SDK rows (`A5`, `A7`) | Retained |
| `rows : DoubleSpendRowsE2E` (28 SDK, CPI, frame, borrow, lamport, owner rows; 4 deployment identities) | Core + Full | `R` / `O-other` | Adopted `A3`, `A4`, `A6` (lifted across `H` via `rowsAtOracle`); deployment identities (`systemId`, `tokenId`, `hPoolNeSys`, `hPoolNeTok`) structural | Retained |
| `AdoptedTxRows` (`preprocess13`, `FailedTransactionRow43`, `RuntimeFaithfulPool33S`, `WriteOwnAccountBoundsRow`, `EntryOwner8`, `EntryData`, `EntryLamports`, `ZRowS`, `ClusterRentMinAt`, `AtomPoolOwnerWrite`, `ZeroAssignAtomRow`) | Core + Full | `R` | Adopted `A1`, `A2`, `A4`, `A6`, 10–11 December rows (`E2EHarvestProposedRuntimeRows`) | Factored out of `ConcreteTx`; same adopted rows |
| `TreeEndpoints`, `AllCallsSucceeded`, `NestedPoolGateS`, `NonPoolBody` | Core + Full | `O-other` | Structural execution-tree and stack-height interface | Retained (non-Pool roots + `CampaignValidatorRunner`) |
| `hCov : receiptCoverage` (`C6` / `G1`) | Neither | `D` | **Discharged by construction**: `campaignTxLog_receiptCoverage` (`E2EHarvestCampaignTrace`) | **Removed (`O-ref` → `D`)** |
| `RootSuccess` (half of `C1`) | Neither | `D` | **Discharged by construction**: `campaignTxLog_committed_thread_and_success` (`E2EHarvestCampaignTrace`) | **Removed (`O-ref` → `D`)** |
| `hSeq : Transactions13` and `Thread21` | Neither | `D` | **Discharged by construction**: `campaignTxLog_transactions13` and `campaignTxLog_committed_thread_and_success` (`E2EHarvestCampaignTrace`) | **Removed (`O-other` → `D`)** |
| `logged : runtimeLogReturns`, `hChunks : poolChunksM31_12`, `NoteCommitmentZeroPreimageBound` (`B2`), `attemptPeak` quadratic room | Neither | `D` (not needed) | Not required by `theoremA2_core` or `theoremA2` | Absent in both Theorem A and Theorem A2 |
| `hFeePayer : PreprocessFeePayerOwnerRow` | Core + Full | `R` | **Adopted 13 December 2026** (Solana runtime fee-payer validation); `balanceFootprint_of_preprocessFeePayerOwnerRow` removes Aspis `natives` | Replaces `balanceFootprint` |
| `hPoolExec : AgaveExecutesPoolEntrypointRow` | Core + Full | `R` | **Adopted 13 December 2026** (trusted toolchain boundary: rustc/SBF, Charon/Aeneas, Agave); isolates remaining half of `C1` | Replaces `hProc` inside `ConcreteTx` |
| `hRetAttr : OnReplies log (CpiReturnDataAttributionRow dc lc)` | Core + Full | `R` | **Adopted 13 December 2026** (trusted toolchain boundary: rustc/SBF, Charon/Aeneas, Agave); `replyCell_of_cpiReturnDataAttributionRow` proves `PaymentMagic` and `wrapperSetterReport` from `AspisX1` | Replaces `ReplyCell` (`C7`) inside `ConcreteTx` |
| `hCopyVis : SignedCopyCpiReadbackRow32` | Core + Full | `R` | **Adopted 13 December 2026** (Agave CPI write-back); `terminalCreationCopyVisible_of_signedCopyCpiReadbackRow32` proves `pair_forest` structure from `AspisX2` | Replaces `TerminalCreationCopyVisible` (`C5`/`G5`) inside `ConcreteTx` |
| `hSha : ∀ H, (eval H driver).1.length ≤ Q` | Core + Full | `O-other` | Shared SHA-256 query budget covering own queries, Pool queries (`≤ 2 * kP`), and verifier queries (`≤ 1585 * kV`); decomposed form in `theoremA2_decomposed_sha` | Retained |
| `hCalls : ∀ H, sum verifierInvocations ≤ k`, `1 ≤ k` | Core + Full | `O-other` | Verifier invocation budget and positive submission regime | Retained |
| `hNatRent`, `hNatInit` (at `initialState`) | Core + Full | `O-other` | Tracked native vaults start Pool-owned and rent-funded at oracle-independent `initialState` | Simplified from `∀ H, before H` to `initialState` |
| `hP2Coll : Poseidon2CR3Bound ... Q_P_tot epsP2Coll collFound` and `hReduceColl` | Full only (absent from Core) | `S` / `O-prob` | Adopted `B1` (`Poseidon2CR3Bound`) for same-note double-spend across distinct `(sk, salt)` | Retained in Full; absent from Core |
| `ReleaseIds.ReturnedIds` (ELF `.rodata` bytes binding) | Conclusion implication (not a hypothesis) | `O-ref` | Pinned-build evidence (`check_verifier_ids.py` verifies both ELFs statically) | Retained in conclusion |
| Aided honest users (`M-F2-9`), SPL vaults (`C8`), SBF compiler refinement (`D5`), extractor runtime (`C12`) | Out of scope | `O-other` | Excluded by Theorem A2 scope (native SOL, attacker only, translated Rust) | Unchanged scope |

### 8.3 Three-round relative non-vacuity witness (`E2ETheoremA2NonVacuity`)

Source: `proofs/end-to-end/E2ETheoremA2NonVacuity.lean` (`NONVACUOUS=RELATIVE`, instantiated on the concrete three-round native-SOL witness from `E2EHarvestNonVacuity`: `n = 3`, `natives = [trackedVault vault]` with `rentMin = 890_880`, one committed `AS8D` deposit crediting `vault` from `5_890_880` to `6_890_880`, one committed `ASQ8` withdrawal debiting `vault` to `4_890_880` and crediting `dest` to `3_000_000`, and one rejected Pool instruction rolling back via `FeeRollback43` while debiting a System-owned `payer` by `5_000` lamports per transaction).

1. **Premises discharged unconditionally by the three-round witness**:
   - By construction inside `theoremA2_core` / `theoremA2`: `Transactions13`, `receiptCoverage`, `Thread21`, `RootSuccess`.
   - Resource budgets: `1 ≤ 3`, `ownQ = 0` (`threeRound_ownSha_zero`), `kP ≤ 3` and `kV ≤ 3` (`threeRound_decomposed_caps` via `canonicalShaCampaign_horizon`), and shared SHA-256 budget `(eval H driver).1.length ≤ 4761 = 0 + 2 * 3 + 1585 * 3` (`threeRound_sha_and_calls_budget` via `shared_sha_budget_of_decomposed`).
   - Transaction preprocessing and rollback rows: **Adopted 13 Dec Row 1 (`hFeePayer : PreprocessFeePayerOwnerRow`)** on every committed transaction, `preprocess13` on every committed transaction (from `rows.systemId`), and `FailedTransactionRow43` on every rolled-back transaction (`threeRoundRunner_all_tx_preprocessing`).
   - Vault preconditions: `hNatRent` (`0 < 890_880`) and `hNatInit` (`NativeVaultShape pool (s0 vault) ∧ 890_880 ≤ 5_890_880`, via `s0_native_vault_init`).
   - Full Theorem A2 collision reduction hook: `hReduceColl` discharged unconditionally by instantiating `collFound := threeRoundSeqP2Coll ...`.
2. **Satisfiability of all four 13 Dec adopted runtime/toolchain rows in the three-round witness model**:
   - Row 1 (`PreprocessFeePayerOwnerRow`): proved directly on the actual three-round trace `ts H` (`threeRound_row1_preprocessFeePayerOwner_sat`), with `vault`'s lamports unchanged during preprocessing and `payer` debited 5,000 lamports per transaction.
   - Row 2 (`SignedCopyCpiReadbackRow32`): `threeRound_row2_signedCopyCpiReadback_sat` constructs `(createExecute, signed)` from any per-key `copyFn` satisfying `SignedCopyCpiReadbackRow32` across every committed root and every log of `ts H`.
   - Row 3 (`CpiReturnDataAttributionRowFor`): `threeRound_row3_cpiReturnDataAttributionFor_sat` constructs `(entryFn, traceFn)` satisfying `OnReplies log (CpiReturnDataAttributionRowFor entryFn traceFn dc lc)` across every committed root of `ts H` for any matching reply log and non-trivially on any concrete `(ixSample, infosSample, some (ixSample.program_id, buf))`.
   - Row 4 (`AgaveExecutesPoolEntrypointRowFor`): `threeRound_row4_agaveExecutesPoolEntrypointFor_sat` constructs `procFn` satisfying `AgaveExecutesPoolEntrypointRowFor procFn pool (rootEnv H r) r` across every committed root of `ts H`.
3. **Premises retained as hypothetical (relative to opaque `AspisX1`/`AspisX2` externals and `B1`)**:
   - In `nonvacuity_theoremA2_core_three_round` (yielding concrete bounds `(4761 + 3) / 2^100 + kappa (4761 + 3 * 1111)` and `(4761 + 3) / 2^100`): opaque external SDK rows (`ContractAny`, `ContractReserve`, `borrow`, `deref`, `rows : DoubleSpendRowsE2E`), committed-root `AdoptedRootRows`, and adopted 13 Dec Rows 2–4 (`hPoolExec`, `hRetAttr`, `hCopyVis`, because concrete `processAt7` and `process_r1_cost_probe_instruction` call opaque Aeneas externals that do not reduce in Lean). Zero Poseidon2 assumptions.
   - In `nonvacuity_theoremA2_three_round` (instantiating `theoremA2_decomposed_sha` with `Q_own = 0, kP = 3, kV = 3`): the same relative hypotheses plus the single adopted `B1` cryptographic assumption `Poseidon2CR3Bound (campaignMassPair (domV D d adv 3) g) Q_P_tot epsP2Coll (threeRoundSeqP2Coll ...)`.

### 8.4 Single-file compilation and axiom audit receipts (Theorem A2 + merged F1/Theorem A closure)

Every module below compiled individually in dependency order on a dedicated Linux x86_64 build host with Lean 4.36.0-rc2 (`-j3`, `-M7000`, inside a cgroup scope with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, at most two Lean processes) against the single pinned `1b85fbcc301` HVZK object set (`e2e-sound` + `harvest-main71` + `mainreplay-20261210`). Every target exited with code 0, zero swaps, and zero forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`).

| Target module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (prefix) | Headline `#print axioms` |
|---|---:|---:|---:|---:|---|---|
| `E2EAdopted20261213` | 0 | 1.54 | 4,539,056 | 0 | `d85cf33cd3a80f25` | 3–7 axioms (0 forbidden) |
| `E2EHarvestProposedRuntimeRows` | 0 | 2.77 | 5,330,184 | 0 | `18e47669371908d4` | `concreteTx_of_adopted_and_proposed`: 89 (0 forbidden) |
| `E2EHarvestCampaignTrace` | 0 | 2.26 | 5,321,604 | 0 | `98a38b5bc684063e` | `campaignTxLog_transactions13`/`_receiptCoverage`/`_committed_thread_and_success`: 14; width/room: 66 (0 forbidden) |
| `E2EHarvestRichRecorded` | 0 | 2.21 | 5,295,088 | 0 | `c1818134b74f3e1b` | `rich_funds_recorded`: 89 (0 forbidden) |
| `E2EHarvestNonVacuity` | 0 | 2.43 | 5,305,944 | 0 | `d172b7cbfa08c995` | `nonvacuity_rich_funds_recorded_three_round`: 89 (0 forbidden) |
| `E2ETheoremAStatement` | 0 | 2.04 | 5,263,612 | 0 | `22446498321f1f3c` | Definitions and `Prop` statements only (0 errors, 0 warnings) |
| `E2ETheoremAPayoutBinding` | 0 | 2.84 | 5,331,120 | 0 | `8459933657cacb9f` | `payout_binding_of_debit`: 79; `unauthenticated_root_history_imp_badExtract`/`same_note_double_spend_imp_p2coll`: 80 (0 forbidden) |
| `E2ETheoremAShaAccounting` | 0 | 2.01 | 5,267,628 | 0 | `adb19ae81145239b` | All 5 exported theorems: 59 each (0 forbidden) |
| `E2ETheoremA` | 0 | 2.30 | 5,297,068 | 0 | `2148753fa5c500d0` | `theoremA_core`, `theoremA`, `theoremA_decomposed_sha`: 89 each (0 forbidden) |
| `E2ETheoremA2` | 0 | 2.18 | 5,292,612 | 0 | `33b34b67818063fb` | `theoremA2_core`, `theoremA2`, `theoremA2_decomposed_sha`: 89 each (0 forbidden; 0 warnings; includes opaque `pool_program_id`, `registry_program_id`) |
| `E2ETheoremA2NonVacuity` | 0 | 2.62 | 5,305,912 | 0 | `780555f4191cec1d` | Budget lemmas: 59; proposed-row witnesses: 66–68; `nonvacuity_theoremA2_core_three_round`, `nonvacuity_theoremA2_three_round`: 89 each (0 forbidden; 0 warnings) |
| Joint import check (`JointThmA2Smoke`: `E2ETheoremA`, `E2ETheoremA2`, `E2ETheoremA2NonVacuity`, `E2EHarvestRichRecorded`, `E2EHarvestNonVacuity`, `E2EAdopted20261213`) | 0 | 1.81 | 5,275,632 | 0 | `29bbf44e6058918b` | All Theorem A, Theorem A2, non-vacuity, and trace-lane F1 declarations typecheck together in one Lean environment on `1b85fbcc301` |

---

## 9. Theorem B: end-to-end soundness with honest users present

Status: **PROVED AND COMPILED** on branch `e2e-thmB` (`E2ETheoremBStatement.lean`, `E2ETheoremBReuse.lean`, `E2ETheoremBAidedExtract.lean`, `E2ETheoremB.lean`, `E2ETheoremBNonVacuity.lean`) against the single pinned HVZK release object set (`1b85fbcc301`). Every module compiled individually with exit code 0, zero swaps, zero warnings, and zero forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`).

### 9.1 Scope, module map, and before/after changes

Theorem B extends Theorem A2 to executions in which honest users are present alongside an adaptive attacker, on the frozen HVZK release pin (`1b85fbcc301`, native SOL vaults only, soundness only). Honest users produce deposits, proofs, and transactions through the translated browser prover and wallet (`Fwallet`, `CompiledPayment`, `uploadLawInd`, `Browser.Scenario`) on payments that the attacker chooses adaptively (`OwnCampaign`), and the attacker may observe, front-run, replay, reorder, or alter honest submissions. Because the covered code sits on the HVZK pin rather than the later Faerie Gold fix, duplicate-salt notes remain in scope of the covered code: an attacker can create fake payments that cannot be spent, while Theorem B bounds unearned or unbound native SOL payouts, unauthenticated root history, unauthorised spending of any honest user's note (altered honest proofs and unspent honest notes), and double spends.

Every premise is written as an explicit binder with zero new structures bundling premises:

1. **Definitions and exact statements (`proofs/end-to-end/E2ETheoremBStatement.lean`)**:
   - `AidedShaBudget`: charges both attacker direct SHA-256 queries (`≤ Q_att`) and honest-user prover SHA-256 queries (`≤ Q_hon`), alongside Pool instructions (`≤ kP`, at most 2 queries each) and reached verifier invocations (`≤ kV`, at most 1,585 queries each), into the single shared counter `Q := Q_att + Q_hon + 2 * kP + 1585 * kV`.
   - M-F2-8 definitions and statement: `AlteredHonestPayoutWithoutWitness`, `HonestNoteWitnessWin`, `RunOwnerKeyCollision`, `RunHonestNoteCollision`, `HonestNoteTheftContract`, `HonestNoteTheftVisible`, `E2EPoolHonestNoteTheft`, `MF28RealAlteredProofStatement`.
   - M-F2-9 definitions and statements: `AidedFailAtC`, `AidedFreshFailureC`, `AidedVPFailC`, `AidedShownReuseFailureC`, `AidedHiddenPatchFailureC`, `candidatesNoOwn`, `MF29AidedExtractionSimStatement`, `MF29AidedHonestNoteTheftHKDFStatement`.
   - Full Theorem B statements: `TheoremBStatement` and `TheoremBBrowserStatement`.
2. **M-F2-8 honest proof reuse and altered-proof soundness (`proofs/end-to-end/E2ETheoremBReuse.lean`)**:
   - `mf28_real_altered_proof` (proves `MF28RealAlteredProofStatement`): any accepted altered honest payout on the Pool trace yields `UnearnedNativePayout`, bounded via `theoremA2_core` and `shared_sha_budget_of_decomposed` by both `(Q + kV) / 2^100 + kappa (Q + kV * 1111)` and `(Q + kV) / 2^100` (zero Poseidon2 assumption required).
   - `e2ePoolTerminalRedirect_imp_honestNoteTheft`, `e2ePoolHonestNoteTheft_sub_contract`, `e2ePoolHonestNoteTheft_mass_le`: links Pool terminal redirections (`E2EPoolTerminalRedirect`) and unspent honest-note spends (`E2EPoolHonestNoteTheft`) directly into `HonestNoteTheftContract`.
   - `runOwnerKeyCollision_global`, `runHonestNoteCollision_global`, `honestNoteWitnessWin_key_or_collision`: reduces any extracted witness matching an honest user's nullifier or owner key (`R0P.ownerKey w.sk = R0P.ownerKey k`) either to direct key recovery (`w.sk = k`) or to a `GlobalPoseidon2Collision4` collision.
   - `aided_split3C`, `aided_split3C_mass`, `aidedVPFailC_cfail`, `aidedVPFailC_avg_le`: splits simulated-world `ownBook`-free extraction failure (`AidedFreshFailureC`) into `AidedVPFailC`, `AidedShownReuseFailureC`, and `AidedHiddenPatchFailureC`, and bounds `AidedVPFailC` by the released verifier soundness rate `2^-100`.
3. **M-F2-9 aided extraction without `ownBook` exclusion (`proofs/end-to-end/E2ETheoremBAidedExtract.lean`)**:
   - `noOwn_pscheduled_no_ownReply_some`, `noOwn_sim_no_ownReply_some`, `ownBook_eq_nil_of_noOwn`: proves that when `E.ownProve c x w seed = HonestCall.Program.done none` (after `inlineFree` charges all attacker proving work into `b.work`, as holds for `modelEnvT` via `modelEnvT_noOwn`), no `.ownReply x (some pub)` event occurs in `entries (simJournal RP E ctx C d)` and `ownBook` is empty on every prefix.
   - `aidedFailAtC_iff_failAtC_of_noOwn`, `aidedShownReuseFailureC_iff_shownReuseFailureC_of_noOwn`, `aidedHiddenPatchFailureC_iff_hiddenPatchFailureC_of_noOwn`, and `mf29_aided_extraction_sim` (proves `MF29AidedExtractionSimStatement`): bounds `AidedFreshFailureC` (with `ownBook` removed) directly in the simulated world by `((work + submissions + calls : ℚ) / 2^100) + shownReuseErr + hiddenPatchErr`.
   - `honestNoteTheft_imp_visible`, `honestNoteTheftVisible_split_noOwn`, `honestNoteWitnessWin_mass_le_ideal`, `mf29_aided_honest_note_theft_hkdf` (proves `MF29AidedHonestNoteTheftHKDFStatement`), plus `sigmaD_const_keyUniformIndep_of_ideal` and `mf29_aided_honest_note_theft_hkdf_proved_unif`: composes owner-adopted `HKDFKeyIndependence`, HVZK simulation (`VisibleTransportFor` + `SimSwapClose` via `transport_swap`), `ownBook`-free aided extraction (`AidedFreshFailureC`), `KDFRandomOracle`, and `Poseidon2CR4Bound` to bound unauthorised spending of both spent and unspent honest notes on `Phi_real`. In `mf29_aided_honest_note_theft_hkdf_proved_unif`, `KeyUniformIndep` on the product ideal law is proved as a theorem rather than assumed.
4. **Composed Theorem B (`proofs/end-to-end/E2ETheoremB.lean`)**:
   - `theoremB` (proves `TheoremBStatement`): composes `theoremA2_decomposed_sha` across `support(Phi_real)` (with `Q_own := Q_att + Q_hon`, placing honest users' SHA-256 queries into shared `Q`) with `E2EHKDFPoolRedirect.pool_discrepancy_shared_margin_of_hkdf_prf` (discharging `hOuter` on `Phi_ideal` via `push_idealKeyProduct_keyUniformIndep` and transferring via adopted `HKDFKeyIndependence`). Deterministically across `support(Phi_real)` and every oracle `H`, it establishes per-master committed nullifier uniqueness (`Nodup`), native vault shape and rent preservation, and Pool-to-Verifier program-ID snapshot binding (including concrete pinned IDs under `ReleaseIds.ReturnedIds`). Probabilistically, it bounds `tableLawExp Phi_real (campaignMass ... badA)`, `tableLawExp Phi_real ((lawPage i).mass (redirectWin i))`, and their sum (both unabsorbed-kappa and strict-D4 forms).
   - `theoremB_browser` (proves `TheoremBBrowserStatement`): composes `theoremA2_decomposed_sha` (with `Q_own := Q_att + Q_hon`) across `Browser.Ready A_avail n_br` with `F2AverageBrowserPool.pool_browser`.

**Before/after summary relative to Theorem A2 (`E2ETheoremA2`) and prior F2 headlines**:
- **Before (Theorem A2 + F2 headlines)**: Theorem A2 covered an unaided attacker only (no honest-user oracle, no altered honest proofs, no honest-note spend resistance); F2 simulated-world extraction excluded `s ∈ ownBook` (`FreshFailureC`), covered only delivered spent notes in `HonestBook`, and required `hOuter : KeyUniformIndep` on `Phi_real` in `pool_browser`.
- **After (Theorem B + M-F2-8 + M-F2-9)**:
  - Honest-user SHA-256 queries (`Q_hon`) are integrated into shared `Q := Q_att + Q_hon + 2 * kP + 1585 * kV` (`AidedShaBudget`, `theoremB`, `theoremB_browser`, `mf28_real_altered_proof`).
  - Altered honest proofs on the Pool trace are proved to yield `UnearnedNativePayout` (`altered_honest_payout_imp_unearned`, `mf28_real_altered_proof`).
  - `s ∉ ownBook` exclusion is removed from simulated-world extraction (`AidedFreshFailureC`, `mf29_aided_extraction_sim`) via `ownBook_eq_nil_of_noOwn`.
  - Unauthorised spending of unspent honest notes (not in `honestBook`) is closed alongside altered honest proofs via `HonestNoteTheftContract`, `HonestNoteTheftVisible`, `HonestNoteWitnessWin`, `runOwnerKeyCollision_global`, and `mf29_aided_honest_note_theft_hkdf_proved_unif`.
  - `hOuter : KeyUniformIndep` is removed from `TheoremBStatement` and `mf29_aided_honest_note_theft_hkdf_proved_unif`, proved on `Phi_ideal` via `idealKeyProduct_keyUniformIndep` and transferred to `Phi_real` via owner-adopted `HKDFKeyIndependence`.

### 9.2 Premise classification table (Theorem B, M-F2-8, and M-F2-9)

Every premise of `mf28_real_altered_proof`, `mf29_aided_extraction_sim`, `mf29_aided_honest_note_theft_hkdf`, `mf29_aided_honest_note_theft_hkdf_proved_unif`, `theoremB`, and `theoremB_browser` is explicit and classified below.

| Atomic premise | Applies to | Class | Status and citation |
|---|---|---|---|
| `ContractAny`, `ContractReserve`, `borrow`, `deref`, `rows : DoubleSpendRowsE2E` (28 SDK/CPI/frame rows), `AdoptedTxRows` | `theoremB`, `theoremB_browser`, `mf28_real_altered_proof` | `R` | Owner-adopted Solana runtime and Rust SDK rows (`A1`–`A7`, 10–11 Dec 2026) |
| `PreprocessFeePayerOwnerRow`, `AgaveExecutesPoolEntrypointRow`, `CpiReturnDataAttributionRow`, `SignedCopyCpiReadbackRow32` | `theoremB`, `theoremB_browser`, `mf28_real_altered_proof` | `R` | **Owner-adopted 13 Dec 2026**; rows 3–4 are the trusted toolchain boundary (rustc/SBF compiler, Charon/Aeneas translation, Agave execution) |
| `contents_exact`, `reserve72`, `hco`, `htz`, `hrange`, `sortTotal`, `sortAdopted`, `dedupTotal`, `dedupAdopted`, `intoIter`, `zRow`, `hrev`, `htry_arr`, `guard2`, `hRevSpec`, `wrap32`, `wrap64`, `row32`, `row64`, `hasref32`, `hAlloc57`, `halloc`, `havail8` | `theoremB`, `theoremB_browser` | `R` | Owner-adopted Rust stdlib and prover rows (`F2F3-PLAN.md` §4.2, `A6`, `A7`) |
| `Transactions13`, `receiptCoverage`, `Thread21`, `RootSuccess` | Discharged in `theoremB`, `theoremB_browser`, `mf28_real_altered_proof` | `D` | Discharged by construction via `E2EHarvestCampaignTrace` (`campaignTxLog_*`) |
| `ownBook` exclusion in simulated-world extraction | Discharged in `mf29_aided_extraction_sim`, `mf29_aided_honest_note_theft_hkdf*` | `D` | Discharged under `hNoOwn` (`E.ownProve = .done none`, matching `inlineFree` / `modelEnvT_noOwn`) by `ownBook_eq_nil_of_noOwn` |
| `hOuter` / `hUnif : KeyUniformIndep` on `Phi_ideal` | Discharged in `theoremB` and `mf29_aided_honest_note_theft_hkdf_proved_unif` | `D` (on `Phi_ideal`) + `S` (transfer) | Proved on `Phi_ideal` via `push_idealKeyProduct_keyUniformIndep` / `sigmaD_const_keyUniformIndep_of_ideal`; transferred to `Phi_real` via adopted `HKDFKeyIndependence` |
| `HKDFKeyIndependence` (`epsHKDFKeyIndep epsPrf NU t Q_hkdf`) | `theoremB`, `mf29_aided_honest_note_theft_hkdf*` | `S` | **Owner-adopted 13 Dec 2026** (`E2EHKDFKeyIndependence.lean`, RFC 5869 / CRYPTO 2010 / Bellare HMAC-PRF) |
| `Poseidon2CR3Bound` (`B1`) and `Poseidon2CR4Bound` (`N1` part 2) | `theoremB`, `theoremB_browser`, `mf29_aided_honest_note_theft_hkdf*` | `S` | Owner-adopted Poseidon2 collision-resistance assumptions (9–10 Dec 2026) |
| `KDFRandomOracle` (`N1` part 1 / Q3) | `theoremB`, `theoremB_browser`, `mf29_aided_honest_note_theft_hkdf*` | `S` | Owner-adopted KDF-ROM key-recovery assumption (10 Dec 2026); retains the width-16 Poseidon2 query-counting caveat (`no_node_program_over_kdf`) |
| `hReal : cands = RD.realCands raux actual` | `theoremB`, `theoremB_browser` | `O-ref` (open / obstructed on `WalletBuilderAux`) | Inherited open F2 premise from `pool_discrepancy_shared_margin` / `pool_browser` (obstructed for `WalletBuilderAux` by `Sim.no_builder_read`; listed openly, not bundled) |
| `wc : WalletStoreContractLive`, `hseen0`, `hA_avail`, `havBelow`, `havFail`, `hinitEmpty`, `hinit_sim` | `theoremB`, `theoremB_browser` | `O-ref` / `O-other` | Open browser wallet nonce-store contract and availability premises inherited from F2 |
| `hOuter` on `Browser.Ready` in `theoremB_browser` | `theoremB_browser` only (discharged in `theoremB`) | `O-prob` | Retained in the direct `pool_browser` form; discharged via `HKDFKeyIndependence` in `theoremB` |
| `Phi_ideal.mass (Provider.bad ...)` residual and zero-row `abort` mass | Conclusions of `theoremB` / `theoremB_browser` | `O-prob` | Explicit residual term in `pool_discrepancy_shared_margin_of_hkdf_prf` and `pool_browser` |
| `hadv`, `hext`, `AidedShaBudget` (`Q_att`, `Q_hon`, `kP`, `kV`), `1 ≤ kV`, `hw`, `hs`, `hc`, `hc1`, `hC`, `hdom`, `hm_len`, `hdistinct`, `hok`, `hQP`, `hne`, `hNH`, `hNatRent`, `hNatInit`, `hReduceColl`, `hCollRed` | Respective theorems | `O-other` / `O-prob` | Explicit work/query budgets, domain coverage, schedule distinctness, initial vault preconditions, and collision-reduction hooks |
| `VisibleTransportFor`, `SimSwapClose`, `SwapResample`, `CallsBelow`, `SimDeliveredAlignedFor`, `ProviderClassified`, `OracleResample`, `TranscriptInclusion`, `HeadInclusion`, `RootInclusion`, `CoinResample`, `PatchFresh` | `mf29_aided_extraction_sim`, `mf29_aided_honest_note_theft_hkdf*` | `D` (instantiated for `MultiTable`/`MultiRpl` in F2) / `O-other` (abstract form) | Generic HVZK simulation, reuse-classification, and patch-freshness premises of the abstract M-F2-8/M-F2-9 theorems |
| `ReleaseIds.ReturnedIds` (ELF `.rodata` bytes binding) | Conclusion implication (not a hypothesis) | `O-ref` | Open pinned-build evidence (`check_verifier_ids.py` verifies both ELFs statically) |
| Chain-adaptive honest schedules (`M-F2-2`), SPL vaults (`C8`), F3 privacy, Faerie Gold duplicate-salt fix, SBF compiler refinement (`D5`), extractor runtime (`C12`) | Out of scope for Theorem B | `O-other` | Explicitly out of scope per 13 Dec owner decisions; follow after Theorem B |

### 9.3 Real-shaped non-vacuity witness (`E2ETheoremBNonVacuity`)

Source: `proofs/end-to-end/E2ETheoremBNonVacuity.lean` (`NONVACUOUS=RELATIVE`), extending the three-round native-SOL witness to an explicit honest-user plus attacker execution:

- **Round 0 (honest user deposit)**: committed `AS8D` deposit (`cDep`), crediting `vault` from `5_890_880` to `6_890_880` lamports (fee payer debited 5,000 lamports during preprocessing).
- **Round 1 (honest user payment)**: honest prover issues 1 direct SHA-256 query (`honQuery`, charging `Q_hon = 1` into shared `Q`), then submits committed `ASQ8` withdrawal (`cWdr`) debiting `vault` from `6_890_880` to `4_890_880 ≥ 890_880` lamports and crediting `dest` from `1_000_000` to `3_000_000` lamports.
- **Round 2 (attacker submission)**: attacker issues 1 direct SHA-256 query (`attQuery`, charging `Q_att = 1` into shared `Q`), then submits a forged/altered instruction (`cRej`) rejected by the Pool and rolled back via `FeeRollback43`, leaving `vault` untouched at `4_890_880` and `dest` at `3_000_000` lamports.

Audit of discharged versus retained hypotheses on the witness:
1. **Discharged unconditionally in `E2ETheoremBNonVacuity.lean`**:
   - `theoremB_threeRound_frames` and `theoremB_threeRound_aidedShaBudget`: `AidedShaBudget` with concrete nonzero honest and attacker query counts `Q_att = 1`, `Q_hon = 1`, `kP = 3`, `kV = 3`, giving shared `Q = 4763 = 1 + 1 + 2 * 3 + 1585 * 3`.
   - `theoremB_threeRound_trace_shape`: exact 3-transaction log `[txDep, txWdr, txRej]` with `vault: 5_890_880 → 6_890_880 → 4_890_880` and `dest: 1_000_000 → 3_000_000`.
   - `PreprocessFeePayerOwnerRow`, `preprocess13`, `FailedTransactionRow43`, `hNatRent`, `hNatInit`, and `hReduceColl` (`theoremBSeqP2Coll`).
   - `nonvacuity_mf29_one_honest_one_attacker`: concrete 1-honest-call plus 1-attacker-submission campaign (`oneHonestOneAttackerCampaign`) with `noOwnWitnessEnv`, discharging `hNoOwn` by `rfl`, proving `ownBook = []` on every prefix and `AidedFailAtC ↔ FailAtC`.
   - `nonvacuity_hkdf_and_keyUniformIndep_sat`: discharges both `HKDFKeyIndependence` (via `hkdfKeyIndependence_sat` when `Phi_real = Phi_ideal` and `0 ≤ epsPrf t Q_hkdf`) and `KeyUniformIndep` (via `sigmaD_const_keyUniformIndep_of_ideal`) for any `NU : Nat` without evaluating `Fin NU → Key`.
   - Direct instantiations `nonvacuity_mf28_three_round` (yielding `(4763 + 3) / 2^100`, zero Poseidon2 assumption) and `nonvacuity_theoremB_three_round` (instantiating full `theoremB` on `Phi_real = Phi_ideal` with `Q = 4763`).
2. **Retained openly as relative hypotheses**:
   - Opaque Aeneas/SDK external rows (`ContractAny`, `ContractReserve`, `borrow`, `deref`, `rows`), committed-root `AdoptedRootRows`, adopted 13 Dec Rows 2–4 (`hPoolExec`, `hRetAttr`, `hCopyVis`), adopted `Poseidon2CR3Bound` (`B1`) in `nonvacuity_theoremB_three_round`, and the F2 prover/wallet rows and open F2 reduction premises (`hReal`, `hadv`, `hext`, `hROM`, `hCollRed`, `hCR`) for `nonvacuity_theoremB_three_round`.

### 9.4 Single-file compilation and axiom audit receipts (Theorem B)

Every module compiled individually in dependency order on a dedicated Linux x86_64 build host with Lean 4.36.0-rc2 (`-j3`, `-M7000`, inside a cgroup scope with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, at most two Lean processes) against the single pinned `1b85fbcc301` HVZK object set. Every target exited with code 0, zero swaps, zero warnings, and zero forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`).

| Target module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (prefix) | Headline `#print axioms` |
|---|---:|---:|---:|---:|---|---|
| `E2ETheoremBStatement` | 0 | 5.04 | 6,899,156 | 0 | `62c19f7a79a2e86e` | Definitions and `Prop` statements only (0 errors, 0 warnings, 0 `sorry`) |
| `E2ETheoremBReuse` | 0 | 3.35 | 6,859,032 | 0 | `3eb96acac9b3a406` | `mf28_real_altered_proof`: 89; `e2ePoolHonestNoteTheft_mass_le`: 62; reuse/collision/VP lemmas: 3 each (0 forbidden) |
| `E2ETheoremBAidedExtract` | 0 | 3.35 | 6,892,748 | 0 | `9f806e4d21347c4c` | `ownBook_eq_nil_of_noOwn`: 1; `mf29_aided_extraction_sim`, `mf29_aided_honest_note_theft_hkdf`, `mf29_aided_honest_note_theft_hkdf_proved_unif`, `sigmaD_const_keyUniformIndep_of_ideal`: 3 each (0 forbidden) |
| `E2ETheoremB` | 0 | 4.01 | 6,870,720 | 0 | `7863238b8e0cb76d` | `theoremB`, `theoremB_browser`: 114 each (standard Lean + opaque Aeneas/SDK externals; 0 forbidden); `tableLawExp_le_const`, `tableLawExp_add`: 3 each |
| `E2ETheoremBNonVacuity` | 0 | 5.23 | 6,896,652 | 0 | `4ec226f233afebf1` | `theoremB_threeRound_aidedShaBudget`: 59; `theoremB_threeRound_trace_shape`: 66; `nonvacuity_mf28_three_round`: 89; `nonvacuity_mf29_one_honest_one_attacker`, `nonvacuity_hkdf_and_keyUniformIndep_sat`: 3 each; `nonvacuity_theoremB_three_round`: 114 (0 forbidden) |
| Joint import check (`JointThmBSmoke`: `E2ETheoremA2`, `E2ETheoremA2NonVacuity`, `E2ETheoremB`, `E2ETheoremBNonVacuity`) | 0 | 2.99 | 6,823,084 | 0 | `de53734a5b9a2eac` | All Theorem A2, M-F2-8, M-F2-9, Theorem B, and non-vacuity declarations typecheck together in one Lean environment on `1b85fbcc301` |

---

## 10. Theorem B2 — Discharging Open F2, Wallet-Store, Availability, and Residual Premises

Status: **SUPERSEDED / VACUOUS AS STATED (see Section 11 and `proofs/end-to-end/audit/AuditB2Vacuity.lean`)**. The modules on `e2e-thmB2` (`E2ETheoremB2ChronoStep.lean`, `E2ETheoremB2Chrono.lean`, `E2ETheoremB2BrowserEnv.lean`, `E2ETheoremB2.lean`, `E2ETheoremB2NonVacuity.lean`) compiled against the pinned HVZK release object set (`1b85fbcc301`), but the independent audit (`AUDIT-B2.md`) and Lean vacuity proofs in Section 11.1 showed that `theoremB2`, `theoremB2_inMemory`, `theoremB2_browser`, `pool_redirect_chronological_of_hkdf_prf`, and both Theorem B2 non-vacuity theorems have jointly contradictory hypotheses (`False`, F-1 / F-2). Section 10 is preserved as the pre-repair record; repaired theorems (`E2ETheoremB2KeyRepair`, `E2ETheoremB2KeyRepairNonVacuity`, `E2ETheoremA3`, `E2ETheoremB3`, `E2ETheoremB3PoseidonBudget`) sit in Section 11.

### 10.1 Diagnosis of `hReal` obstruction and proof architecture

In Theorem B (`E2ETheoremB.lean`, Table 9.2), the open `O-ref` premise `hReal : cands = RD.realCands raux actual` was obstructed on `WalletBuilderAux` by `F2AverageViewObstruction.Sim.no_builder_read`. Inspection of `F2AverageViewObstruction.lean`, `F2AverageInstallResidual.lean`, and `F2MorningAbstractChronological.lean` established that this obstruction is a **modelling artefact** in the `WalletBuilderAux` interface rather than a vulnerability in the wallet or prover code:

1. **Exact cause of the obstruction**: `walletDrawView` projected a `TapeDraw` to `(d.oracle|_dom, fun k => (d.simSamplerCoins k).simCoins)`. That projection discarded three pieces of data that `observe` reads:
   - `rowTapes : Multi.TapeFor P` (used by `MultiRpl.provider` to generate simulated proofs),
   - `realCoins : PC50` (unused by the simulated prover, whereas `Sim.no_builder_read` proved that no function of `WalletBuilderAux` can recover `realCoins` or the off-domain oracle table), and
   - off-domain SHA-256 answers `d.oracle q` for `q ∉ dom`.
   Because `observe` runs on a bare SHA-only `OwnCampaign` with no KDF query interface (`F2Count.no_campaign_bound`), the old theorem also carried opaque reduction parameters `(p, A_aux, J_aux, extra, advF2, extF2, QP, ne, NH, collFoundF2)` and unproved hooks (`hadv`, `hext`, `hCollRed`).
2. **Repair and discharge (`E2ETheoremB2ChronoStep.lean`, `E2ETheoremB2Chrono.lean`)**:
   - The adversary interface is switched from opaque `(advF2, extF2)` over `WalletBuilderAux` to an explicit KDF-counted `OwnDriver` `(ownDrv, drv)` with budget `OwnDriver.Within ... QA`, paired with the canonical plan `traceMaskPlan`.
   - `observe_abstract_step` (`E2ETheoremB2ChronoStep.lean`) specialises `abstract_chronological_witness_bound` directly to `observe` on `restrictLaw Phi` over the common ordinal tape `ObserveCommon := (↥dom → State) × ROMCoins D b.calls`. `projectROMCoins` retains the row tapes needed by the simulator while `fixedOutside_common_hLaw` eliminates `realCoins`, and the post-challenge key-recovery algorithm `observeProbeQAlg` is constructed explicitly rather than postulated via `hReal`.
   - Off-domain SHA-256 reads are bounded quantitatively via `observe_escape_bound_sigmaD` by `10^-5 * (b.work + 1527 * b.calls + b.submissions) / 2^100`, which `escape_le_walletMargin` proves is strictly bounded by `walletMargin b` (`0.00001 < 0.971445`, `0.00001 < 0.698142`, `0.01527 < 0.049887`).
   - **Performance and memory note (per `AGENTS.md`)**: During development, directly passing `let`-aliased `compiledRows (sched z.1)` into `projectROMCoins`/`restoreView` caused a 7.37–7.54 GiB Lean `isDefEq` blowup (`exit=134`) because Lean unfolded `QM31` `Fintype` terms while checking definitional equality between `(protSigOfCompiled (sched i)).2` and `MultiTable.protocols (compiledRows (sched i))`. Replacing the `let`-aliases with explicit `campaignDemand_covers_compiled` and a `HEq`-transport lemma (`packetCollision_v_heq`) over abstract `(rows, Q)` reduced compilation to 3.53 s / 6.32 GiB (`E2ETheoremB2ChronoStep`) and 4.61 s / 6.56 GiB (`E2ETheoremB2Chrono`).

### 10.2 Before/after summary and exact premise counts

Every premise in `TheoremB2Statement`, `theoremB2`, `theoremB2_inMemory`, and `theoremB2_browser` is an explicit binder (zero premise-bundling structures).

| Headline theorem | Hypothesis count (F1 + F2) | Opaque F2 reduction binders | Store / availability / model-store premises | `Provider.bad` / zero-row residual in conclusion |
|---|---:|---|---|---|
| `theoremB` (unchanged, `E2ETheoremB.lean`) | **45** (`11 + 34`) | 10 (`p, A_aux, J_aux, extra, advF2, extF2, QP, ne, NH, collFoundF2`) | 7 open (`wc, hseen0, hA_avail, havBelow, havFail, hinitEmpty, hinit_sim`) | Unbounded `Phi_ideal.mass (Provider.bad ...) - (Provider.margin + walletMargin)` |
| `theoremB2` (`E2ETheoremB2.lean`, vacuous per F-1) | **33** (`11 + 22`, **-12**) | **0** (all removed; explicit `OwnDriver` + `QA`) | 1 open source-refinement premise (`BrowserOpfsNonceStoreRow`, `O-ref`, NOT proposed for adoption) + `hA_avail` | **0** (superseded; see Section 11) |
| `theoremB2_inMemory` (`E2ETheoremB2.lean`, vacuous per F-1) | **32** (`11 + 21`, **-13**) | **0** | **0** browser-environment rows (`inMemoryPairKeyStore` proved directly) + `hA_avail` | **0** (superseded; see Section 11) |
| `theoremB_browser` (unchanged, `E2ETheoremB.lean`) | **37** (`11 + 1 hpos + 25`) | 9 (`A_aux, J_aux, extra, advF2, extF2, QP, ne, NH, collFoundF2`) + `fallback` | 5 open (`wc, hseen0, havBelow, havFail, hinitEmpty, hinit_sim` minus `hA_avail`) + open `hOuter` | Zero-row `rawLaw.mass (len = 0 ∧ abort)` + requires `hpos` |
| `theoremB2_browser` (`E2ETheoremB2.lean`, vacuous per F-1/F-2) | **27** (`11 + 16`, **-10** vs `theoremB_browser`, **-18** vs `theoremB`) | **0** (no `fallback`) | 1 open source-refinement premise (`BrowserOpfsNonceStoreRow`, `O-ref`, NOT proposed for adoption); `hA_avail`, `hreturned`, `hwt`, `het`, `hmu`, `hnu`, `hguards`, `hpos`, `hOuter` discharged | **0** (superseded; see Section 11) |

Specific discharges proved in `E2ETheoremB2ChronoStep.lean`, `E2ETheoremB2Chrono.lean`, `E2ETheoremB2BrowserEnv.lean`, and `E2ETheoremB2.lean`:
1. **Goal 1 (`hReal`, `WalletBuilderAux`, opaque reduction)**:
   - Removed `hReal`, `hext`, `hCollRed`, `hQsum`, `hQP`, `hne`, `hNH`, `p`, `A_aux`, `J_aux`, `extra`, `advF2`, `extF2`, `QP`, `ne`, `NH`, `collFoundF2`.
   - Replaced `hadv` by explicit adversary KDF budget `OwnDriver.Within ... QA`; extractor KDF count is proved `≤ 100` inside `observeProbeQAlg`.
2. **Goal 2 (wallet store, availability, model-provider stores)**:
   - `hinitEmpty` and `hinit_sim`: proved unconditionally via `emptyModelStore` (`emptyModelStore_nonces`, `emptyModelStore_nonces_length_le`).
   - `havBelow` and `havFail`: proved unconditionally for arbitrary per-call WebCrypto availability `avail : Nat → Fin 8 → Fin 16 → Bool` via `fullAttemptAvail` (`aCap = 8`) and `rngCapOf avail := firstFalseFrom ...` (`havBelow_rngCapOf`, `havFail_rngCapOf`). Arbitrary mid-campaign `getrandom` failures are permitted with zero hypotheses.
   - `wc : WalletStoreContractLive` and `hseen0 : (seen s0).card ≤ 2^80`:
     - For the translated Rust in-memory store (`inMemoryPairKeyStore`), both are proved with **zero** environment assumptions (`inMemoryPairKeyStore_contractLive`, `pairStoreSeen_nil_card_le`, `pairStoreSeen_card_le_2_80`), yielding `theoremB2_inMemory`.
     - For the browser OPFS `nonces.bin` store, both are reduced (`walletStoreContractLive_of_browserOpfsRow`, `seen0_le_of_browserOpfsRow`, using `browserOpfsCapacity = 65536 ≤ 2^80`) to the open source-refinement premise `BrowserOpfsNonceStoreRow` (`O-ref`, Section 10.4 — **NOT proposed for owner adoption**).
   - `hA_avail`, `hreturned`, `hwt`, `het`, `hmu`, `hnu`, `hguards`: additionally proved in `theoremB2_browser` for `Browser.entries fullAttemptAvail` via `Browser.config` and `Browser.success`.
3. **Goal 3 (`Provider.bad`, zero-row abort residual, closed numeric bound)**:
   - `provider_bad_traceMaskPlan_zero` and `provider_bad_browserPlans_zero`: prove `Phi.mass (Provider.bad ...) = 0` under `hreturned`.
   - `escape_le_walletMargin`: absorbs `campaignEscapes` strictly into `walletMargin b`.
   - `browser_zero_row_redirect_mass_zero` and `browser_admission_redirect_le`: prove that when `(Browser.schedule fullAttemptAvail x).length = 0`, zero honest payments are prepared or delivered, so honest-payment redirect (`abort := fun _ => False`) has mass `0` and `hpos` is eliminated from `theoremB2_browser`.
   - `epsB4_add_epsP2Coll_le_d4` and `theoremB2_closed_numeric_sum`: establish the closed numeric soundness bound for F1 + F2:
     - Exact (for all `QA : Nat`):
       `((Q + kV) / 2^100 + epsP2Coll Q_P_tot) + ((b.work + b.submissions + b.calls) / 2^100 + (epsB4 (2^20) (QA + 100) + epsP2Coll (QA + 100)) + epsHKDFKeyIndep epsPrf (2^20) t Q_hkdf)`.
     - Simplified D4 (when `QA ≤ 2^112`):
       `((Q + kV + b.work + b.submissions + b.calls) + (((QA + 100) + 1) / 2^115 + 3 * (QA + 100) / 2^34)) / 2^100 + epsP2Coll Q_P_tot + epsHKDFKeyIndep epsPrf (2^20) t Q_hkdf`,
       where `Q := Q_att + Q_hon + 2 * kP + 1585 * kV`.

### 10.3 Premise classification table (Theorem B2)

| Atomic premise | Applies to | Class | Status and citation |
|---|---|---|---|
| `ContractAny`, `ContractReserve`, `borrow`, `deref`, `rows : DoubleSpendRowsE2E`, `AdoptedTxRows` | `theoremB2`, `theoremB2_inMemory`, `theoremB2_browser` | `R` | Owner-adopted Solana runtime and Rust SDK rows (`A1`–`A7`, 10–11 Dec 2026) |
| `PreprocessFeePayerOwnerRow`, `AgaveExecutesPoolEntrypointRow`, `CpiReturnDataAttributionRow`, `SignedCopyCpiReadbackRow32` | `theoremB2`, `theoremB2_inMemory`, `theoremB2_browser` | `R` | Owner-adopted 13 Dec 2026 (rows 3–4 are the trusted toolchain boundary) |
| Rust stdlib / prover rows (`contents_exact` through `havail8`, 23 rows) | `theoremB2`, `theoremB2_inMemory`, `theoremB2_browser` | `R` | Owner-adopted Rust stdlib and prover rows (`F2F3-PLAN.md` §4.2, `A6`, `A7`) |
| `hReal`, `hext`, `hCollRed`, `hQsum`, `hQP`, `hne`, `hNH`, `WalletBuilderAux`, opaque `(advF2, extF2)` | Discharged across all three Theorem B2 headlines | `D` | Proved via `observe_abstract_step`, `observe_chronological_witness_bound`, and `pool_redirect_chronological_of_hkdf_prf` |
| `Provider.bad` residual and `campaignEscapes` | Discharged across all three Theorem B2 headlines | `D` | Proved `Provider.bad = 0` (`provider_bad_traceMaskPlan_zero`) and `campaignEscapes ≤ walletMargin b` (`escape_le_walletMargin`) |
| `havBelow`, `havFail`, `hinitEmpty`, `hinit_sim` | Discharged across all three Theorem B2 headlines | `D` | Proved unconditionally via `rngCapOf` (`havBelow_rngCapOf`, `havFail_rngCapOf`) and `emptyModelStore` |
| `wc : WalletStoreContractLive`, `hseen0` | Discharged in `theoremB2_inMemory` / `theoremB3_inMemory` (0 assumptions); reduced to `BrowserOpfsNonceStoreRow` in `theoremB2` / `theoremB2_browser` | `D` (in-memory) / `O-ref` (browser OPFS) | `inMemoryPairKeyStore_contractLive` + `pairStoreSeen_nil_card_le` (proved); browser OPFS remains an open source-refinement premise (`O-ref`, Section 10.4 — NOT proposed for adoption) |
| `hA_avail`, `hreturned`, `hwt`, `het`, `hmu`, `hnu`, `hguards`, `hpos`, `hOuter`, zero-row redirect mass | Discharged in `theoremB2_browser` (`hA_avail`–`hguards` retained on general `sched` in `theoremB2` / `theoremB2_inMemory`) | `D` (`theoremB2_browser`) / `O-other` (general `sched`) | Proved for `Browser.entries fullAttemptAvail` via `Browser.config`, `Browser.success`, and `browser_admission_redirect_le` |
| `BrowserOpfsNonceStoreRow` | `theoremB2`, `theoremB2_browser` (absent from `theoremB2_inMemory` and `theoremB3_inMemory`) | `O-ref` (**OPEN SOURCE-REFINEMENT PREMISE — NOT PROPOSED FOR ADOPTION**) | Bundles Aspis's own untranslated JS/WASM bridge code and mismatches `rpc_bridge.js` in three ways (Finding F-10, Section 10.4) |
| `HKDFKeyIndependence` (`epsHKDFKeyIndep epsPrf NU t Q_hkdf`) | `theoremB2*`, `theoremB3*` | `S` | Owner-adopted 13 Dec 2026 (`E2EHKDFKeyIndependence.lean`) |
| `Poseidon2CR3Bound` (`B1`) and `hCR : observePacketCollision ≤ epsP2Coll (...)` (`CR4`) | `theoremB2*`, `theoremB3*` | `S / O-prob` (query-counting caveat; F-6) | Owner-adopted Poseidon2 collision-resistance assumptions (9–10 Dec 2026), **with open `O-prob` query-counting caveat**: `theoremB2*` under-charged `hCR` at `QA + 100` (omitting `extFast`'s 8,000 permutation calls and non-KDF Poseidon2 calls). Repaired in `E2ETheoremB3PoseidonBudget.lean` (`Q_P_f2 = Q_P_adv + Q_P_hon + 8000`) with formal `O-prob` obstruction `ownDriver_within_uncounted_poseidon_witness` (Section 11.5) |
| `KDFRandomOracle` on explicit `observeProbeQAlg` / `observePkProbeQAlg` | `theoremB2*`, `theoremB3*` | `S / O-prob` | Owner-adopted KDF-ROM key-recovery assumption (10 Dec 2026); retains the width-16 Poseidon2 query-counting caveat (`no_node_program_over_kdf`, `ownDriver_within_uncounted_poseidon_witness`) |
| `AidedShaBudget`, `1 ≤ kV`, `hw`, `hs`, `hc`, `hc1`, `hC`, `hdom`, `hm_len`, `hdistinct`, `hWithin`, `hKey`, `hViewIndep`, `hok`, `hNatRent`, `hNatInit`, `hRedA` | Respective Theorem B2 headlines | `O-other` / `O-prob` | Explicit adversary/honest budgets, carrier containment, schedule distinctness, ideal key coordinate structure (contradictory in `theoremB2*` per F-1/F-2; repaired in `E2ETheoremB2KeyRepair` and `E2ETheoremB3`), and initial native vault preconditions |
| Chain-adaptive honest schedules (`M-F2-2`) | Out of scope for Theorem B2 / B3 (evaluated, deferred) | `O-other` | Direct outer-coordinate attachment is obstructed by `drawLaw_outer_schedule_opposite_branch_error` (`F2MorningAdaptiveScheduleBoundary.lean`); internal continuation path (`agame`, `reachedRowInventory_campaign_cap`) requires a dedicated follow-up lane for the call-time conditional root-hit union bound |

### 10.4 Open browser source-refinement premise: `BrowserOpfsNonceStoreRow` (`O-ref`, NOT proposed for adoption; Finding F-10)

`AspisE2E.TheoremB2.BrowserOpfsNonceStoreRow` (`proofs/end-to-end/E2ETheoremB2BrowserEnv.lean:195-207`) is classified as an **open source-refinement premise (`O-ref`) and is NOT proposed for owner adoption**.

- **Why it cannot be adopted as a browser-environment row**: Per the 10 December 2026 policy, runtime rows may model external environment primitives only, never refinement gaps in Aspis's own code. `BrowserOpfsNonceStoreRow` asserts that `stStore.reserve` refines `jsOpfsStep (browserOpfsAppendOk diskOk) partialRecord stopOnError`, which bundles four pieces of Aspis's own untranslated JavaScript and Rust/WASM glue together with browser APIs:
  1. `demo-solflare-browser/src/browser_payment.rs:10-13` (`Reserver` delegating to `Bridge::reserve_nonce`),
  2. `demo-solflare-browser/src/rpc_bridge.rs:21-26, 266-268` (JSON serialisation, 64-char hex encoding, JSON parsing, boolean mapping),
  3. `demo-solflare-browser/web/flow-worker.js:11-15` (Web Lock acquisition and `globalThis.demoRpcBridge` binding),
  4. `demo-solflare-browser/web/rpc_bridge.js:10, 27-30, 38-72, 154-158, 187` (65,536-slot 80-byte record layout, startup replay, checksum verification, `reserveRecord`, duplicate check, `try/catch` dispatch).
- **Concrete mismatches against `rpc_bridge.js` (Finding F-10)**:
  1. When OPFS is unavailable (`!nonceFile`), `rpc_bridge.js:21, 66` falls back to an unbounded, non-persistent in-memory `Set`, whereas `BrowserOpfsNonceStoreRow` assumes the 65,536-slot `nonces.bin` file model.
  2. `rpc_bridge.js:154-158, 187` catches errors without latching a sticky `stopped` flag (`stopOnError = false` only), whereas `E2ETheoremB2NonVacuity.lean:267, 270` instantiated `stopOnError = true`.
  3. `rpc_bridge.js:49` replays legacy `kind === 'nonce'` entries from `ledger.jsonl` into `reservations` without counting them against `NONCE_CAPACITY = 65536`, so `(toOpfs s0).pairs.length + (toOpfs s0).journalSeen.card` can exceed `65536` even when `seen.card ≤ 2^80` holds.
- **What a genuinely environmental browser row would state**: A valid browser-environment row (for a future browser JS-to-model refinement proof) would state **only** the three external browser Web-API / runtime primitives:
  1. **Web Locks API**: `navigator.locks.request(name, {ifAvailable: true}, cb)` grants the lock to at most one worker/tab context in the same origin while the callback promise remains pending.
  2. **OPFS `FileSystemSyncAccessHandle`**: a per-file mutable byte array within the origin where any `write(buf, {at: off})` followed by `flush()` that returns without throwing persists `buf` at `[off, off + buf.length)` across subsequent `read()` calls and reloads (modulo external site-data eviction), and any storage/I/O error throws.
  3. **JavaScript single-threaded worker / `#[wasm_bindgen(catch)]` FFI transport**: synchronous single-threaded event-loop execution of `Set` / `Uint8Array` / `JSON`, and non-corrupting UTF-8 string / exception delivery across `#[wasm_bindgen(catch)]`.
- **In-memory alternative with zero browser premises**: Both `theoremB2_inMemory` (superseded by F-1) and the repaired single-experiment headline **`theoremB3_inMemory`** (`proofs/end-to-end/E2ETheoremB3.lean`, Section 11.4) discharge `wc` and `hseen0` directly from the translated Rust `inMemoryPairKeyStore` with zero browser/JS assumptions.

### 10.5 Real-shaped non-vacuity witness (`E2ETheoremB2NonVacuity`)

Source: `proofs/end-to-end/E2ETheoremB2NonVacuity.lean` (`NONVACUOUS=RELATIVE`).

- **Witness construction**:
  - Reuses the 3-round native-SOL trace (`Q_att = 1`, `Q_hon = 1`, `kP = 3`, `kV = 3`, shared `Q = 4763`; `vault: 5_890_880 → 6_890_880 → 4_890_880 ≥ 890_880`; `dest: 1_000_000 → 3_000_000`; rejected attacker round rolled back via `FeeRollback43`).
  - Concrete mid-campaign WebCrypto `getrandom` failure (`midFailAvail`): call 0 fails on attempt 2 (`rngCapOf_midFailAvail_zero : rngCapOf midFailAvail 0 = 2`), call 1 succeeds on all 8 attempts (`rngCapOf_midFailAvail_one : rngCapOf midFailAvail 1 = 8`).
  - Concrete mid-campaign OPFS disk failure (`midFailDiskOk`, failing closed on reservation 5) with `BrowserOpfsNonceStoreRow` discharged unconditionally (`midFailDiskOk_row_sat`).
  - Concrete 1-honest-call + 1-KDF-derivation + 1-SHA-query + 1-submission `OwnDriver` (`oneCallOneSubDriver`, `oneCallOneSubBudget = { work := 1, submissions := 1, calls := 1 }`, `QA = 1`), with `OwnDriver.Within ... 1` (`oneCallOneSubDriver_within`) and `OwnInClass` (`oneCallOneSubDriver_inClass`) proved unconditionally.
  - Direct relative instantiations `nonvacuity_theoremB2_three_round` (`theoremB2`) and `nonvacuity_theoremB2_inMemory_three_round` (`theoremB2_inMemory`), both yielding the concrete closed numeric soundness bound:
    `((4769 : ℚ) + (102 / 2^115 + 303 / 2^34)) / 2^100 + epsP2Coll Q_P_tot + epsHKDFKeyIndep epsPrf (2^20) t Q_hkdf`.
- **Discharged unconditionally on the witness**: `AidedShaBudget`, 3-round trace shape, `PreprocessFeePayerOwnerRow`, `preprocess13`, `FailedTransactionRow43`, `hNatRent`, `hNatInit`, `hReduceColl`, `BrowserOpfsNonceStoreRow` (`midFailDiskOk_row_sat`), `wc`, `hseen0`, `havBelow`, `havFail` (`midFailAvail`), `hinitEmpty`, `hinit_sim`, `OwnDriver.Within`, `OwnInClass`, all budget inequalities (`hw`, `hs`, `hc`, `hc1`, `QA ≤ 2^112`), `HKDFKeyIndependence` (`Phi_real = Phi_ideal`), `hReal`, and `Provider.bad = 0`.
- **Retained openly as relative hypotheses**: opaque Aeneas/SDK external rows, committed-root `AdoptedRootRows`, adopted 13 Dec Rows 2–4, adopted `Poseidon2CR3Bound` (`B1`), schedule well-formedness / carrier containment for abstract index `I`, and adopted `KDFRandomOracle` / `Poseidon2CR4` (`observePacketCollision`).

### 10.6 Single-file compilation and axiom audit receipts (Theorem B2)

Every module compiled individually in dependency order on a dedicated Linux x86_64 build host with Lean 4.36.0-rc2 (`-j3`, `-M7000`, inside a cgroup scope with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, at most two Lean processes) against the single pinned `1b85fbcc301` HVZK object set. Every target exited with code 0, zero swaps, zero warnings, and zero forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`).

| Target module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (prefix) | Headline `#print axioms` |
|---|---:|---:|---:|---:|---|---|
| `E2ETheoremB2ChronoStep` | 0 | 3.53 | 6,625,968 | 0 | `93e8e1c625fea316` | `campaignDemand_covers_compiled`: 5; `observe_abstract_step`: 29 (0 forbidden) |
| `E2ETheoremB2Chrono` | 0 | 4.61 | 6,879,156 | 0 | `3093b7bf03138967` | `escape_le_walletMargin`, `epsB4_add_epsP2Coll_le_d4`: 3 each; `observe_chronological_witness_bound`: 29; `pool_redirect_chronological_of_hkdf_prf`: 87 (0 forbidden) |
| `E2ETheoremB2BrowserEnv` | 0 | 3.43 | 6,626,048 | 0 | `f1a6ee98c8d481d5` | Store/availability/OPFS-row/numeric lemmas: 2–3 each; `provider_bad_traceMaskPlan_zero`: 8; `provider_bad_browserPlans_zero`, `browser_zero_row_redirect_mass_zero`, `browser_admission_redirect_le`: 13 each (0 forbidden) |
| `E2ETheoremB2` | 0 | 6.90 | 6,979,908 | 0 | `1d34caad8bcc9c7a` | `theoremB2`, `theoremB2_inMemory`, `theoremB2_browser`: 114 each (standard Lean + opaque Aeneas/SDK externals; 0 forbidden) |
| `E2ETheoremB2NonVacuity` | 0 | 4.47 | 6,921,396 | 0 | `17990d83e2eb1b25` | `rngCapOf_midFailAvail_zero`, `rngCapOf_midFailAvail_one`: 1 each; `midFailDiskOk_row_sat`, `oneCallOneSubDriver_within`: 3 each; `oneCallOneSubDriver_inClass`: 4; `nonvacuity_theoremB2_three_round`, `nonvacuity_theoremB2_inMemory_three_round`: 114 each (0 forbidden) |
| Joint import check (`JointThmB2Smoke`: `E2ETheoremA2`, `E2ETheoremA2NonVacuity`, `E2ETheoremB`, `E2ETheoremBNonVacuity`, `E2ETheoremB2`, `E2ETheoremB2NonVacuity`) | 0 | 2.95 | 6,840,816 | 0 | `36db3063b25ce13a` | All Theorem A2, Theorem B, Theorem B2, and non-vacuity declarations typecheck together in one Lean environment on `1b85fbcc301` |

---

## 11. Theorem B2 Audit Repair Log (`e2e-repair-b2`)

Status: **SUPERSEDED BY SECTION 12 (THEOREM B4)** for the `E2ETheoremB3*` composition (`AUDIT-B3.md` and `proofs/end-to-end/audit/AuditB3Probes.lean` established Findings B3-1 through B3-9; `E2ETheoremB3*.lean` and `E2ETheoremA3.lean` are preserved unchanged as the pre-repair record). All modules on `e2e-repair-b2` compiled individually on the build host (`-j3`, `-M7000`, `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`) against the single pinned HVZK release object set (`1b85fbcc301`) with exit code 0, zero swaps, zero warnings, and zero forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`).

### Audit Finding Summary (F-1 through F-10)

| Finding | Status | Repaired Lean target / Ledger section | What remains open (honest boundary) |
|---|---|---|---|
| **F-1** (vacuous `{baseLaw, hnonempty, hKey, hViewIndep}`) | **Confirmed & Repaired** | `audit/AuditB2Vacuity.lean` (confirmation); `E2ETheoremB2KeyRepairStep.lean`, `E2ETheoremB2KeyRepair.lean`, `E2ETheoremB2KeyRepairNonVacuity.lean` (zero-free-hypothesis witness, `[propext, choice, Quot.sound]`) | Closed for the repaired key/view/plan interface (`userMaskPlan` + `pkPlanProbeQAlg`). Superseded `theoremB2*` kept untouched as historical baseline. |
| **F-2** (`hKey` forces schedule length `≥ 2^20`) | **Confirmed & Repaired** | `audit/AuditB2Vacuity.lean`; `E2ETheoremB2KeyRepair.lean` (`NU : Nat`, `ownerOf`, arbitrary nonempty `0 < (sched i).length`), `E2ETheoremB2KeyRepairNonVacuity.lean` (`NU = 2, m = 3 < 2^20`) | Closed. |
| **F-3** (disconnected F1 & F2 experiments) | **Repaired** | `E2ETheoremB3Oracle.lean` (`unifiedMass`, `uploadLawInd_campaignMass_le`, `unifiedMass_f1_le`), `E2ETheoremB3Calls.lean` (`UnifiedAdversary`), `E2ETheoremB3.lean` (`theoremB3_unified`, `theoremB3_inMemory`) | Closed for single-experiment composition (one measure, one SHA-256 oracle `d.oracle`, one `UnifiedAdversary`, one `extractedPoolCalls`, one budget `(b, kP, QA)`). F1/F2 `BadExtractV` and `redirectWin` are summed by one union bound on `unifiedMass`. |
| **F-4** (unconstrained `calls`; unspent honest notes omitted) | **Partially Repaired (explicit open HVZK item)** | `E2ETheoremB3Calls.lean` (`extractedPoolCalls`, `extractedPoolCalls_nonempty_of_committed_terminal`, `E2EPoolUnspentHonestNoteTheft`, `unspent_honest_note_theft_imp_badExtract_or_key_or_coll`), `E2ETheoremB3.lean` | Deterministic `extractedPoolCalls` eliminates `calls := []`, and `E2EPoolUnspentHonestNoteTheft` is unconditionally reduced to `BadExtractV ∨ ExtractedHonestNullifierCollision ∨ ExtractedHonestKeyHit`. Discharging the remaining `ExtractedHonestKeyHit` disjunct on unspent honest notes (`s ∉ honestBook`) requires lifting `AspisRRPageOut3Sim7` / `AspisRRPageOut3Final7` from `RedirectContract` (`firstContactPos`) to `HonestNoteTheftContract` (`candidatesNoOwn`) and remains **open (`O-prob`)**. |
| **F-5** (`TheoremABad` misses pre-existing masters) | **Repaired** | `E2ETheoremA3.lean` (`theoremA3_core`, `theoremA3`, `theoremA3_decomposed_sha`, `theoremA3_preexisting_master_in_fullTs`, `theoremA3_preexisting_vault_coexistence`), composed into `E2ETheoremB3.lean` | Closed for any reachable pre-existing Pool state reached by `nPre` prior transactions from `deployState` (`fullTs = preTxs ++ campTxs`). `theoremA2` kept untouched. |
| **F-6** (`hCR` under-charged at `QA + 100`; non-KDF Poseidon2 uncounted) | **Repaired + Obstruction Proved** | `E2ETheoremB3PoseidonBudget.lean` (`extFast_poseidon_budget`, `poseidonBudgetF2`, `pool_redirect_repaired_poseidon_counted`, `ownDriver_within_uncounted_poseidon_witness`), wired into `E2ETheoremB3.lean`, Table 10.3 reclassified `S / O-prob` | `extFast`'s 8,000 permutation calls and `Q_P_hon` are now explicitly counted in `Q_P_f2 = Q_P_adv + Q_P_hon + 8000`. Non-KDF Poseidon2 calls in arbitrary `OwnDriver` continuations cannot be bounded syntactically by `OwnDriver.Within` (proved by `ownDriver_within_uncounted_poseidon_witness`), so `Q_P_adv` / `hCR` remains an explicit **open `O-prob` caveat** until the adversary interface instruments width-16 Poseidon2 calls. |
| **F-7** (unlinked `Q_P_tot, epsPrf, t, Q_hkdf`) | **Partially Addressed** | `poseidonBudgetUnified` (`Q_P_adv + Q_P_hon + 64 * kP + 8000 * kV`) and `poseidonBudgetF2` (`Q_P_adv + Q_P_hon + 8000`) in `E2ETheoremB3PoseidonBudget.lean`; `epsHKDFKeyIndepSha256` in `E2EHKDFKeyIndependence.lean` | `epsPrf`, `t`, `Q_hkdf`, `Q_P_adv`, `Q_P_hon`, and `Q_P_tot` remain explicit symbolic parameters in `theoremB3_unified` (no syntactic RAM-time bound on Lean continuations; `O-prob` / `O-other`). |
| **F-8** (out-of-support quantification) | **Repaired** | `E2ETheoremB2KeyRepair.lean`, `E2ETheoremB3PoseidonBudget.lean`, `E2ETheoremB3.lean` | Closed: schedule, compilation, driver, carrier, and row-key hypotheses are scoped to finite distribution support (`Phi_ideal` / `Phi_real` / `inSupp`). |
| **F-9** (ledger drift on 13 Dec runtime rows) | **Repaired** | `SOUND-LEDGER.md` banner and §§1.1, 2.3, 2.4, 8.1, 8.2, 8.3, 9.2, 10.3 | Closed: one consistent classification (`R`, adopted 13 Dec 2026; rows 3–4 = trusted toolchain boundary) across the entire ledger. |
| **F-10** (`BrowserOpfsNonceStoreRow` proposed for adoption) | **Reclassified (not proposed)** | `SOUND-LEDGER.md` §§10.2, 10.3, 10.4; `E2ETheoremB3.lean` (`theoremB3_inMemory` avoids it completely) | Kept as an **open source-refinement premise (`O-ref`, NOT proposed for adoption)** with the three `rpc_bridge.js` mismatches and the genuinely environmental browser-API boundary documented in Section 10.4. |

### 11.1 Step 1 — Lean confirmation of Findings F-1 and F-2 (`proofs/end-to-end/audit/AuditB2Vacuity.lean`)

- **Proved**:
  - `AspisE2E.AuditB2Vacuity.f1_b2_hypotheses_false`: derives `False` unconditionally from the exact four hypotheses `{baseLaw, hnonempty, hKey, hViewIndep}` of `TheoremB2Statement`, `theoremB2`, `theoremB2_inMemory`, `pool_redirect_chronological_of_hkdf_prf`, and both Theorem B2 non-vacuity theorems (`E2ETheoremB2.lean:137,148,209,308-311`).
  - `AspisE2E.AuditB2Vacuity.f1_b2_browser_hypotheses_false`: specialises F-1 to `Browser.Ready fullAttemptAvail n_br` for every `n_br : Nat` (`theoremB2_browser`).
  - `AspisE2E.AuditB2Vacuity.f2_hKey_forces_length_ge_2_20`: proves from `hKey` alone (without `hViewIndep`) that `(sched (mkI (b0, fun u => keyOfNat u.val))).length ≥ 2^20`.
  - `AspisE2E.AuditB2Vacuity.f2_browser_hKey_false_lt_2_20`: proves from `{baseLaw, hKey}` alone that `n_br < 2^20 → False` on `Browser.entries fullAttemptAvail`.
- **Before / after**:
  - *Before*: `AUDIT-B2.md` gave a paper proof of F-1 and F-2; `SOUND-LEDGER.md` recorded Lean confirmation as pending.
  - *After*: F-1 and F-2 are formally proved in Lean with zero `sorry`, zero warnings, and standard axioms only (`[propext, choice, Quot.sound]` for the general theorems).
- **Compile receipt**:

| Target module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (prefix) | Headline `#print axioms` |
|---|---:|---:|---:|---:|---|---|
| `audit/AuditB2Vacuity` | 0 | 3.43 | 6,870,192 | 0 | `9b7a1a8bcaeb3f0b` | `f1_b2_hypotheses_false`, `f2_hKey_forces_length_ge_2_20`: `[propext, choice, Quot.sound]` (3 axioms, 0 forbidden); `f1_b2_browser_hypotheses_false`, `f2_browser_hKey_false_lt_2_20`: 14 axioms (standard + Rust slice/vec externals in `Browser`, 0 forbidden) |

### 11.2 Step 2 — Repair of Findings F-1, F-2, and F-8 (`E2ETheoremB2KeyRepairStep`, `E2ETheoremB2KeyRepair`, `E2ETheoremB2KeyRepairNonVacuity`)

- **Root causes removed**:
  - *F-1 (key-collision vacuity and `anchor_root` dependence)*: `traceMaskIndex` previously matched schedule rows by spending-key value equality (`traceInputKey cs[row].compiled = key`), so colliding key tuples in `Fin NU → Key` flipped row masks when a single user's key changed and contradicted `hViewIndep`; moreover, `F2Fac.erase` cleared only `nullifier` while leaving `anchor_root` intact, even though Merkle roots in a real wallet depend on `R0P.ownerKey (ks u)`. The repaired construction replaces value-based masking with user-identity masking (`userMaskIndex ownerOf u`, `userMaskPlan`) and introduces `pkPlanProbeQAlg` / `observePkProbeQAlg`, which take a `ks u`-independent pre-challenge view `view u i : ViewAux` together with the challenger's public owner key `pk := R0P.ownerKey (ks u)` to reconstruct `userMaskPlan` via `planOf`.
  - *F-2 (exact-length `2^20` artefact)*: `scheduleTraceKey` previously indexed `Fin (2^20)` through `fixedEntry`, forcing every schedule to have length at least `2^20` under `hKey`. The repaired interface parameterises the user count by an arbitrary `NU : Nat` (`NU ≤ 2^20` for the D4 simplification) with an explicit row-ownership map `ownerOf : ∀ i, Fin (sched i).length → Fin NU` and row-key consistency `hRowKey`, allowing any nonempty schedule length `1 ≤ (sched i).length ≤ 2^20` (and allowing a single user to own multiple payments).
  - *F-8 (out-of-support quantification)*: per-index compilation, carrier, driver, and row-key premises in `observe_pk_chronological_witness_bound` and `pool_redirect_repaired_of_hkdf_prf` are restricted to the finite support of `Phi_real` / `Phi_ideal` (`i ∈ Phi.weights.map Prod.fst`, or `inSupp i` for `pool_redirect_repaired_of_hkdf_prf`).
- **Before / after**:
  - *Before*: `E2ETheoremB2Chrono.pool_redirect_chronological_of_hkdf_prf` required `key := scheduleTraceKey sched hnonempty`, `hKey : ∀ u b0 ks, scheduleTraceKey sched hnonempty (mkI (b0, ks)) u = ks u`, and `hViewIndep` on `traceMaskPlan`; as proved in `AuditB2Vacuity.lean`, those hypotheses jointly imply `False` (F-1) and force `(sched _).length ≥ 2^20` (F-2).
  - *After*:
    - `AspisE2E.TheoremB2Repair.observe_pk_abstract_step` (`proofs/end-to-end/E2ETheoremB2KeyRepairStep.lean`) proves the abstract chronological witness step under user-identity masking (`userMaskPlan`) and `ownerKey`-parametric plan reconstruction (`planOf (view u i) (R0P.ownerKey (key i u))`) for arbitrary `NU : Nat` and arbitrary nonempty schedule length.
    - `AspisE2E.TheoremB2Repair.observe_pk_chronological_witness_bound` and `AspisE2E.TheoremB2Repair.pool_redirect_repaired_of_hkdf_prf` (`proofs/end-to-end/E2ETheoremB2KeyRepair.lean`) lift the repaired step to the Pool-level F2 redirect bound (both exact and D4-simplified for any `NU ≤ 2^20`).
    - `AspisE2E.TheoremB2Repair.NonVacuity.repaired_f1_f2_interface_nonvacuity` and `repaired_f1_f2_packet_bound_closed` (`proofs/end-to-end/E2ETheoremB2KeyRepairNonVacuity.lean`) construct a concrete 2-user, 3-payment schedule (`NU = 2`, `m = 3 < 2^20`, `ownerOf = [0, 0, 1]`, with `anchor_root := wordsOf (R0P.ownerKey (ks (ownerOf row)))` explicitly depending on `ownerKey`) and instantiate every single hypothesis of the repaired key/view/plan/HKDF/packet-bound theorem (`common_packet_bound_dep_of_hkdf_prf` with `GSConcreteInterpolation.initial` and `pkPlanProbeQAlg`) with zero free hypotheses and only standard Lean axioms `[propext, choice, Quot.sound]`.
- **Compile receipts**:

| Target module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (prefix) | Headline `#print axioms` |
|---|---:|---:|---:|---:|---|---|
| `E2ETheoremB2KeyRepairStep` | 0 | 7.41 | 6,665,044 | 0 | `1a784a9e95eb43b4` | `userMask_matches`, `restoreRows_userMask`: 8; `observe_common_hHon_userKey`: 10; `pkPlanProbeQAlg_count`: 3; `abstract_pk_chronological_witness_bound`: 13; `observe_pk_abstract_step`: 29 (0 forbidden) |
| `E2ETheoremB2KeyRepair` | 0 | 5.99 | 6,884,036 | 0 | `6aaa7782b1fe4c82` | `epsB4_add_epsP2Coll_le_d4_of_le`: 3; `observe_pk_chronological_witness_bound`: 29; `pool_redirect_repaired_of_hkdf_prf`: 87 (0 forbidden) |
| `E2ETheoremB2KeyRepairNonVacuity` | 0 | 3.86 | 6,813,280 | 0 | `3d90a2f7fcc81988` | `repaired_f1_f2_interface_nonvacuity`, `repaired_f1_f2_packet_bound_closed`: `[propext, choice, Quot.sound]` (3 axioms each, 0 forbidden, 0 free hypotheses) |

### 11.3 Step 3 — Repair of Finding F-5: Reachable Pre-Existing Pool States from Deployment (`proofs/end-to-end/E2ETheoremA3.lean`)

- **Root cause removed**: In `E2ETheoremA2.lean` (kept untouched), `UnauthenticatedRootHistory` and `SameNoteDoubleSpend` quantified over `L : Reached.PathLedger` with `∃ pre, ts H = pre ++ (L.initTx :: L.rest)`, where `L.initTx` is a committed `AS8I` (`initialize`) transaction starting from `PreInitClean`. Because `ts H` started only at `initialState` (where `hNatInit` already required native vaults to be Pool-owned), pre-existing Pool masters initialized prior to `initialState` had no `AS8I` inside `ts H` and were invisible to `UnauthenticatedRootHistory` and `SameNoteDoubleSpend`.
- **Before / after**:
  - *Before*: `theoremA2` evaluated `TheoremABad` on a single suffix `ts H` starting from an already-initialized `initialState`, leaving `UnauthenticatedRootHistory` and `SameNoteDoubleSpend` vacuous on pre-existing Pool masters.
  - *After*: `AspisE2E.TheoremA.theoremA3_core`, `theoremA3`, and `theoremA3_decomposed_sha` (`proofs/end-to-end/E2ETheoremA3.lean`) run `nPre + nCamp` validator rounds starting from a deployment genesis state `deployState` (`fullTs H := campaignTxLog pool runner deployState fullStream`), decomposing by construction (`campaignTxLog_drop`, `receiptCoverage_drop`) into a prior history `preTxs H` reaching `initialState H` and a campaign suffix `campTxs H = (fullTs H).drop nPre` reaching `after H`. Native-vault preconditions `hNatInit` are stated at the reachable post-prefix state `initialState H` (not `deployState`), so `PreInitClean` at `deployState` and `hNatInit` at `initialState H` coexist (`theoremA3_preexisting_vault_coexistence`). `UnearnedNativePayout` is bounded over `campTxs H`, while `UnauthenticatedRootHistory`, `DuplicateNullifier`, and `SameNoteDoubleSpend` are bounded over the full deployment-to-end trace `fullTs H = preTxs H ++ campTxs H` (`TheoremA3BadCore`, `TheoremA3Bad`), covering every master initialized during `preTxs H` with its pre-existing root history and nullifier markers (`theoremA3_preexisting_master_in_fullTs`) as well as masters initialized during `campTxs H`. Setting `nPre = 0` recovers `theoremA2`.
- **Compile receipt**:

| Target module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (prefix) | Headline `#print axioms` |
|---|---:|---:|---:|---:|---|---|
| `E2ETheoremA3` | 0 | 2.51 | 5,472,136 | 0 | `fe7cd10ebf97c20e` | `campaignTxLog_drop`, `receiptCoverage_drop`, `theoremA3_preexisting_master_in_fullTs`, `theoremA3_preexisting_vault_coexistence`: 14 each; `theoremA3_core`, `theoremA3`, `theoremA3_decomposed_sha`: 89 each (standard Lean + opaque Aeneas/SDK externals; 0 forbidden) |

### 11.4 Step 4 — Repair of Findings F-3 and F-4: Single-Experiment Composed Theorem B3 (`E2ETheoremB3Oracle`, `E2ETheoremB3Calls`, `E2ETheoremB3`)

- **Root causes removed**:
  - *F-3 (disconnected F1 and F2 experiments)*: `theoremB2` previously combined two unrelated experiments sharing only the outer index `i ~ Phi_real`, with separate adversaries (`select`/`step` vs `ownDrv`/`drv`), separate SHA-256 random oracles (`campaignMass (domV ...) g` vs `uploadLawInd ... dom`), separate Pool call lists (`ts i` vs unconstrained `calls i d`), and unrelated budgets (`Q_att, Q_hon, kP, kV` vs `b, QA`). `E2ETheoremB3Oracle.lean` defines one joint probability measure `unifiedMass Phi_real lawPage` over `(i, d, coins)` and proves (`uploadLawInd_campaignMass_le`, `unifiedMass_f1_le`, zero new assumptions, zero error term) that whenever F1's carrier satisfies `domV D d0 (adv i) kV ⊆ dom`, F1's `campaignMass` bound transfers identically onto the exact same SHA-256 random oracle `H := d.oracle` drawn by F2's `uploadLawInd`. `E2ETheoremB3Calls.lean` defines one unified interactive adversary `UnifiedAdversary W` compiled deterministically both to F2's `OwnDriver W EntryContext Unit` (`toOwnDriver`) and to F1's `canonicalShaCampaign` (`unifiedSelect` / `unifiedStep`, replaying prior round SHA-256 answers from `hist`, preceded by `nPre` prior-chain rounds from `deployState` to `initialState` per F-5; `unified_submitPool_coherence`). One unified budget `(b, kP, QA)` drives both F1 (`Q_own := b.work + 1526 * b.calls`, `kV := b.submissions`, `Q := Q_own + 2 * kP + 1585 * kV`) and F2 (`b`, `QA`), and one `Poseidon2CR3Bound` is stated directly on `unifiedMass` (eliminating the separate F1 outside-oracle parameter `g`).
  - *F-4 (unconstrained `calls` and unspent honest notes)*: `E2ETheoremB3Calls.lean` eliminates the free `calls` parameter by defining deterministic `extractedPoolCalls pool ((eval d.oracle (driver i)).2.map ShaFrame.visible)` directly from the campaign's visible stream, proving `extractedPoolCalls_nonempty_of_committed_terminal` (`calls` cannot be `[]` whenever a committed Pool terminal instruction succeeds) and `extractedPoolCalls_committed_and_frame`. It also defines `E2EPoolUnspentHonestNoteTheft` (a committed Pool terminal in `extractedPoolCalls` spending a nullifier `R0P.nullifierHash key salt` for an honest key `key ∈ List.ofFn (key i)` even when its statement is absent from `honestBook`) and proves deterministically (`unspent_honest_note_theft_imp_badExtract_or_key_or_coll`) that any such spend implies `BadExtractV ∨ ExtractedHonestNullifierCollision ∨ ExtractedHonestKeyHit`.
- **Before / after**:
  - *Before*: `theoremB2` and `theoremB2_inMemory` summed two disconnected expectations on separate oracles/adversaries/budgets, accepted an arbitrary `calls` function (`calls := fun _ _ => []` made `redirectWin` identically `False`), and excluded unspent honest notes from the bad event.
  - *After*: `AspisE2E.TheoremB3.theoremB3_unified` and `theoremB3_inMemory` (`proofs/end-to-end/E2ETheoremB3.lean`) bound the single unified event `TheoremA3Bad ∨ redirectWin ∨ (unspentTheftWin ∧ ¬ ExtractedHonestKeyHit)` on one probability measure `unifiedMass Phi_real lawPage`, one SHA-256 oracle `d.oracle`, one `UnifiedAdversary`, one deterministic `extractedPoolCalls`, and one unified budget `(b, kP, QA)`, integrating F-1/F-2/F-8 (`pool_redirect_repaired_of_hkdf_prf`) and F-5 (`theoremA3_and_unspent_imp_badExtract_or_coll`). `theoremB3_inMemory` discharges `wc` and `hseen0` with zero browser/JS assumptions via the translated Rust `inMemoryPairKeyStore` (`BrowserOpfsNonceStoreRow` is not used or proposed).
- **Explicitly remaining open on F-4**: `E2EPoolUnspentHonestNoteTheft` is unconditionally reduced to `BadExtractV ∨ ExtractedHonestNullifierCollision ∨ ExtractedHonestKeyHit` inside `theoremB3_unified` (so every forged or nullifier-colliding spend of an unspent honest note is bounded). Discharging the remaining `ExtractedHonestKeyHit` disjunct on unspent honest notes (`s ∉ honestBook`) requires lifting the `AspisRRPageOut3Sim7` / `AspisRRPageOut3Final7` HVZK simulation swap from `RedirectContract` (`firstContactPos`, `s ∈ honestBook`) to `HonestNoteTheftContract` (`candidatesNoOwn` over all `≤ b.submissions` accepted fresh submissions). That HVZK lift is not bundled as a fake premise and remains open (`O-prob`).
- **Compile receipts**:

| Target module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (prefix) | Headline `#print axioms` |
|---|---:|---:|---:|---:|---|---|
| `E2ETheoremB3Oracle` | 0 | 2.70 | 6,464,524 | 0 | `de6af30019f97ab1` | `uniform_superset_campaignMass_le`, `uploadLawInd_campaignMass_le`, `unifiedMass_mono`, `unifiedMass_union_le`, `unifiedMass_f2_eq`: `[propext, choice, Quot.sound]` (3 axioms each); `unifiedMass_f1_le`: 5 axioms (0 forbidden) |
| `E2ETheoremB3Calls` | 0 | 3.59 | 6,851,996 | 0 | `5eebbcc5a40a1bd5` | `extractedPoolCalls_nonempty_of_committed_terminal`: 14; `extractedPoolCalls_committed_and_frame`: 66; `unspent_honest_note_theft_imp_badExtract_or_key_or_coll`: 67; `theoremA3_and_unspent_imp_badExtract_or_coll`: 89 (0 forbidden) |
| `E2ETheoremB3` | 0 | 6.13 | 7,082,576 | 0 | `143482c8f9b237c6` | `theoremB3_unified`, `theoremB3_inMemory`: 114 each (standard Lean + opaque Aeneas/SDK externals; 0 forbidden; updated in Step 5 to use `pool_redirect_repaired_poseidon_counted`) |

### 11.5 Step 5 — Repair of Finding F-6: Full Poseidon2 Query Budget Accounting and `O-prob` Obstruction (`E2ETheoremB3PoseidonBudget`, `E2ETheoremB3`)

- **Root cause addressed**: In `E2ETheoremB2.lean` and `E2ETheoremB2KeyRepair.lean`, `hCR` bounded `observePacketCollision` by `epsP2Coll (QA + 100)`, omitting `extFast`'s width-16 Poseidon2 permutation calls (up to 8,000 per extracted submission), honest provers' Poseidon2 evaluations (`Q_P_hon`), and non-KDF Poseidon2 evaluations inside arbitrary Lean continuations of `OwnDriver`.
- **Before / after**:
  - *Before*: `pool_redirect_repaired_of_hkdf_prf` (and `theoremB2*`) coupled the KDF query budget and the Poseidon2 collision budget into a single parameter `QA + 100`, under-charging `epsP2Coll` and misclassifying `hCR` as pure `S`.
  - *After*: `proofs/end-to-end/E2ETheoremB3PoseidonBudget.lean` proves:
    1. `extFast_poseidon_budget`: links `AspisRRFastDec.extFast` directly to its counted mirror `extFastP` (`extFastP_fst`) and its proved bound `≤ 8000` width-16 `R0P.poseidonPermutation` calls (`extFastP_snd_le_8000`).
    2. `poseidonBudgetF2 Q_P_adv Q_P_hon := Q_P_adv + Q_P_hon + 8000` and `poseidonBudgetUnified Q_P_adv Q_P_hon kP kV := Q_P_adv + Q_P_hon + 64 * kP + 8000 * kV`.
    3. `witness_mass_le_ideal_or_collision_split`, `common_packet_bound_dep_split`, `abstract_pk_chronological_witness_bound_split`, `observe_pk_abstract_step_counted`, `epsB4_add_epsP2Coll_split_le_d4`, and `pool_redirect_repaired_poseidon_counted`: decouple the syntactically counted KDF budget `QA + 100` (entering `epsB4 NU (QA + 100)`) from the full counted Poseidon2 permutation budget `Q_P_f2 := Q_P_adv + Q_P_hon + 8000` (entering `epsP2Coll Q_P_f2`, both exact and simplified D4 for `NU ≤ 2^20`, `Q_P_f2 ≤ 2^114`), wired directly into `theoremB3_unified` and `theoremB3_inMemory` (`proofs/end-to-end/E2ETheoremB3.lean`).
    4. **Formal `O-prob` obstruction (`ownDriver_within_uncounted_poseidon_witness`)**: for every `N_perm : Nat`, `uncountedPoseidonDriver q0 N_perm` evaluates `R0P.poseidonPermutation` `N_perm` times inside its continuation while satisfying `OwnDriver.Within own (uncountedPoseidonDriver q0 N_perm) 0` (`QA = 0`). Because `OwnDriver.Within` counts only `.derive` nodes and cannot syntactically restrict non-KDF Poseidon2 evaluations inside arbitrary Lean continuations, the Poseidon2 collision hypothesis (`Q_P_adv` / `hCR`) carries an explicit open **`O-prob`** query-counting caveat (not pure `S`).
- **Compile receipts**:

| Target module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (prefix) | Headline `#print axioms` |
|---|---:|---:|---:|---:|---|---|
| `E2ETheoremB3PoseidonBudget` | 0 | 7.97 | 7,063,440 | 0 | `8bf8d41d6421994d` | `extFast_poseidon_budget`, `epsB4_add_epsP2Coll_split_le_d4`, `witness_mass_le_ideal_or_collision_split`, `common_packet_bound_dep_split`: `[propext, choice, Quot.sound]` (3 axioms each); `ownDriver_within_uncounted_poseidon_witness`: 4; `abstract_pk_chronological_witness_bound_split`: 13; `pool_redirect_repaired_poseidon_counted`: 87 (0 forbidden) |
| `E2ETheoremB3` (F-6 upgrade) | 0 | 6.13 | 7,082,576 | 0 | `143482c8f9b237c6` | `theoremB3_unified`, `theoremB3_inMemory`: 114 each (0 forbidden) |

### 11.6 Step 6 — Ledger consistency fixes (Findings F-9, F-10, and F-6 classification)

- **F-9 (one consistent classification of the four 13 Dec rows)**: Updated the ledger banner and Sections 1.1, 2.3, 2.4, 8.1, 8.2, and 8.3 so `PreprocessFeePayerOwnerRow`, `SignedCopyCpiReadbackRow32`, `CpiReturnDataAttributionRow`, and `AgaveExecutesPoolEntrypointRow` are classified uniformly as **`R` (adopted by owner decision on 13 December 2026; rows 3 and 4 form the trusted toolchain boundary)** throughout the document, matching Sections 9.2 and 10.3.
- **F-10 (`BrowserOpfsNonceStoreRow` not proposed for adoption)**: Reclassified `BrowserOpfsNonceStoreRow` in Sections 10.2, 10.3, and 10.4 as an **open source-refinement premise (`O-ref`, NOT proposed for owner adoption)** because it bundles Aspis's own untranslated JS/WASM glue (`browser_payment.rs`, `rpc_bridge.rs`, `flow-worker.js`, `rpc_bridge.js`) and diverges from `rpc_bridge.js` in three concrete ways (in-memory fallback without OPFS, no sticky `stopped` flag, and legacy `ledger.jsonl` replay outside `NONCE_CAPACITY = 65536`). Documented in Section 10.4 what a genuinely environmental browser row would state (only Web Locks exclusive serialisation, OPFS `FileSystemSyncAccessHandle` byte-array persistence and throw-on-error semantics, and `#[wasm_bindgen(catch)]` string/exception transport).
- **F-6 (`hCR` classification)**: Reclassified `hCR` (`observePacketCollision`) and `KDFRandomOracle` in Table 10.3 from pure `S` to **`S / O-prob`**, reflecting both the `extFast` / `Q_P_hon` / `Q_P_adv` accounting repair in `E2ETheoremB3PoseidonBudget.lean` and the formally proved continuation obstruction `ownDriver_within_uncounted_poseidon_witness`.
- **Section 10 status**: Marked Section 10 (`theoremB2*`) explicitly as **SUPERSEDED / VACUOUS AS STATED** with pointers to `AuditB2Vacuity.lean` and the repaired Section 11 theorems.

---

## 12. Theorem B4 — Audit B3 Repair (`e2e-repair-b3`)

Status: **SUPERSEDED BY SECTION 13 (THEOREMS A4 & B5)** following independent audit `docs/end-to-end/AUDIT-B4.md` and `proofs/end-to-end/audit/AuditB4Indep.lean` (which confirmed `witnessImpossible` and `noFirstDepositLoad` on the B4/A3 examples, `distinctKeyBranch` collision-event absorption, `allTargets` unrestricted salt quantification, `calls = []` under `.stop`, and two §12 ledger errors on the SHA cap split and F1 collision inequality). Section 12 is preserved unchanged as the pre-repair record; `E2ETheoremA3.lean` and `E2ETheoremB4*.lean` remain untouched. Nine Lean modules (`E2ETheoremB4Oracle.lean`, `E2ETheoremB4Run.lean`, `E2ETheoremB4TheftModel.lean`, `E2ETheoremB4TheftStep.lean`, `E2ETheoremB4Theft.lean`, `E2ETheoremB4.lean`, `audit/AuditB4Probes.lean`, `E2ETheoremB4NonVacuityA3.lean`, and `E2ETheoremB4NonVacuity.lean`) compiled individually on the build host (`-j3`, `-M7000`, `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`) with exit code 0, zero swaps, zero warnings, and zero forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`). `E2ETheoremA3.lean` and `E2ETheoremB3*.lean` remain untouched.

### Audit Finding Summary (B3-1 through B3-9)

| Finding | Status | Before (`theoremB3_unified` / `theoremB3_inMemory`) | After (`theoremB4_unified` / `theoremB4_inMemory`) | Open residual |
|---|---|---|---|---|
| **B3-1** (`NU = 0` derives `False`; no compiled full witness for `theoremA3` or `theoremB3_*`) | **Repaired** | `NU` had no lower bound (`NU = 0` implied `False` via `AuditB3Probes.b3_nu_zero_hypotheses_false`); no module instantiated all hypotheses of `theoremA3` or `theoremB3_*`. | Explicit `1 ≤ NU` premise excludes `NU = 0` (`AuditB4Probes.b4_nu_zero_excluded`). `E2ETheoremB4NonVacuityA3.lean` and `E2ETheoremB4NonVacuity.lean` instantiate every hypothesis of `theoremA3` and `theoremB4_inMemory` / `theoremB4_unified` on a real-shaped 3-round witness (`NU = 2`, `nPre = 1`, `nCamp = 2`, 1 honest deposit, 1 honest payment, 1 attacker submission). | Witnesses are `NONVACUOUS=RELATIVE` (matching `E2ETheoremA2NonVacuity`): opaque Aeneas Rust/SDK externals, committed-root `AdoptedRootRows`, runtime boundary Rows 2–4, and adopted cryptographic assumptions remain explicit parameters. |
| **B3-2** (`unifiedMass` places F1 and F2 on one measure and one SHA-256 oracle) | **Preserved & extended** | `unifiedMass` shared `(i, d, coins)` and `H := d.oracle` with zero extra error for F1. | `E2ETheoremB4Oracle.lean` lifts `unifiedMass` to `unifiedSeedMass` over `UploadSeedSample`, sharing `(seeds, rc, d)` and `H := d.oracle` between F1 and F2 with zero extra F1 error (`unifiedSeedMass_f1_param_le`), exact F2 marginal (`unifiedSeedMass_f2_eq`), and an explicit complement mass bound (`unifiedSeedMass_not_fresh_nz_le`) for `KeysFresh ∧ AllBatchNonZeroTape0`. | None. |
| **B3-3** (Divergent F1 and F2 runs: free `honestCall`, `callSucceededBool` vs `rustVerdict`, F1-only `nPre`, double-counted `b.work`, 1,526 honest-call SHA charge) | **Repaired** | F1 ran a randomness-blind `honestCall`, branched on `callSucceededBool` while F2 branched on `rustVerdict`, hid `nPre` rounds from F2, required `hCaps` and double-counted `2*kP + 1585*kV`, and charged 1,526 SHA-256 queries per honest call. | `UnifiedAdversary4` (`E2ETheoremB4Run.lean`) drives F1 honest calls from the exact same `(seeds, rc, store)` as F2's `Fwallet` (`honestWalletModelProg_sync_Fwallet`), branches both F1 and F2 on the same Pool outcome `(sc, ans)`, exposes all `nPre + nCamp` rounds to both F1 and F2 via `withPreHistory`, proves `(eval H driver4).1.length ≤ b.work + honestCallShaCap * b.calls` and `verifierInvocations ≤ b.submissions` directly from `hC : OwnInClass` (no `hCaps`, no double-count), and derives `honestCallShaCap = 28,424,750` from prover cost lemmas. Probes 2 and 3 refuted in `AuditB4Probes.lean`. | Exact F1/F2 lockstep holds on `KeysFresh ∧ AllBatchNonZeroTape0`; the complement probability is accounted for explicitly by `freshNzFailBound b.calls (seen s0).card`. |
| **B3-4** (`calls := []` via `nPre = 0, nCamp = 0` or `honestCall := .done none`) | **Repaired** | `nPre = 0, nCamp = 0` forced `extractedPoolCalls = []` and made `unifiedBad` identically `False`; `honestCall := fun _ _ _ => .done none` silenced `callThenSubmit`. | Explicit `1 ≤ nCamp` and `b.submissions = nPre + nCamp` exclude zero-round campaigns and silent truncation (`AuditB4Probes.b4_zero_rounds_excluded`); removing `honestCall` eliminates the `.done none` bypass (`AuditB4Probes.b4_callThenSubmit_syncs_and_emits_call`). | None. |
| **B3-5** (`¬ ExtractedHonestKeyHit` excised key-recovery theft of unspent honest notes; manual log-alignment conjunct) | **Repaired** | `unspentTheftWin ∧ ¬ ExtractedHonestKeyHit` was identically `False` against any key-leaking protocol; `E2EPoolUnspentHonestNoteTheft` carried a manual `(HonestCall.visible L)[k]?` alignment conjunct. | `E2EPoolHonestNoteTheft4` removes both `¬ ExtractedHonestKeyHit` and the manual alignment conjunct (`AuditB4Probes.b4_key_recovery_unspent_theft_in_bad_event`). `E2ETheoremB4TheftModel.lean` lifts the full `kLive = 7` real-wallet HVZK swap (`honest_note_theft_wallet7_averaged_public_aux_shared`) to `HonestNoteTheftContractFor`; `E2ETheoremB4TheftStep.lean` and `E2ETheoremB4Theft.lean` scan all `≤ b.submissions` accepted submissions (`allAcceptedScan`) and bound key recovery and collisions under adopted HKDF-SHA256 PRF, KDF-ROM (`QA + 101 * b.submissions`), and Poseidon2 CR4 (`poseidonBudgetTheft`). | Retains the adopted cryptographic assumptions (HKDF-SHA256 PRF, KDF-ROM, Poseidon2 CR4) and the `Q_P_adv` `O-prob` caveat below. |
| **B3-6** (`theoremA3` F-5 repair on reachable `nPre` histories; single-instruction `CampaignValidatorRunner`) | **Preserved / Open scope** | `theoremA3` repaired F-5 for `nPre`-round histories from `deployState`, with `hNatInit` at post-prefix `initialState H`, subject to single-instruction transactions per slot. | Preserved inside `theoremB4_unified` / `theoremB4_inMemory` with `withPreHistory` exposing `nPre` rounds to both F1 and F2, and witnessed on a real-shaped `nPre = 1, nCamp = 2` trace in `E2ETheoremB4NonVacuityA3.lean` and `E2ETheoremB4NonVacuity.lean`. | Single-instruction-per-slot `CampaignValidatorRunner` and charging the `nPre` prefix into `(b, Q)` remain open scope boundaries (`O-other`). |
| **B3-7** (Fixed schedules `sched i`, `hdistinct`, all-path `OwnInClass`/`OwnDriver.Within`, `b.calls ≤ 2^20`, single-instruction runner) | **Open (explicit scope)** | Fixed honest schedule per `i`, distinct honest public inputs (`hdistinct`), all-path query caps, `b.calls ≤ 2^20`, single-instruction runner. | Unchanged; stated explicitly as Theorem B4's scope boundary. | Chain-adaptive honest schedules (`M-F2-2`) and multi-instruction transactions remain out of scope (`O-other`) for dedicated follow-up lanes. |
| **B3-8** (Nine unlinked parameters; unused `poseidonBudgetUnified`) | **Partly repaired** | `Q_P_tot`, `Q_P_adv`, `Q_P_hon`, `epsPrf`, `t`, `Q_hkdf`, `nPre`, `nCamp`, and non-KDF `QA` were free or unlinked; `poseidonBudgetUnified` was never called. | Five items are now linked or fixed: `1 ≤ NU`, `1 ≤ nCamp`, `b.submissions = nPre + nCamp`, `kV = b.submissions`, `epsPrf` fixed to concrete `epsSha256Prf`, `Q_P_tot := poseidonBudgetUnified4 Q_P_adv Q_P_hon b.submissions b.submissions` (`= poseidonBudgetUnified`, `AuditB4Probes.b4_sha_and_poseidon_budget_wiring`), and `Q_P_theft := poseidonBudgetTheft Q_P_adv Q_P_hon b.submissions = Q_P_adv + Q_P_hon + 8000 * b.submissions`. | **Open `O-prob` / `O-other`**: `Q_P_adv` (uncounted width-16 Poseidon2 calls in Lean continuations remain unenforceable by `OwnDriver.Within`, proved in `AuditB4Probes.b4_uncounted_poseidon_o_prob_still_applies`), `Q_P_hon`, `t`, and `Q_hkdf` remain explicit numeric resource inputs of `theoremB4_*`. |
| **B3-9** (Section 11 overstatements on F-3, F-4, witness coverage, and `poseidonBudgetUnified`) | **Repaired** | Section 11 overstated F-3 as closed, claimed `calls := []` was eliminated, overstated witness coverage for `theoremB3_*`, and cited unused `poseidonBudgetUnified`. | Section 11 is marked superseded by Section 12, and Section 12 records exact before/after statements, honest Repaired / Partly Repaired / Open tags for B3-1..B3-9, reference numeric bounds, and verified compile receipts for all nine B4 modules. | None. |

### 12.1 Single-run F1/F2 synchronisation and SHA-256 accounting (`E2ETheoremB4Oracle`, `E2ETheoremB4Run`)

Theorem B4 runs one interactive adversary (`UnifiedAdversary4 W`) on one probability space (`unifiedSeedMass b.calls Phi_real lawSeed`) and one SHA-256 random oracle (`H := x.2.2.oracle`).

- **Shared upload seeds and synchronised honest wallet calls**: `E2ETheoremB4Oracle.lean` constructs `uploadSeedLaw` over `UploadSeedSample n S := (Fin n → Fin 8 → Seed32) × (Fin n → PC50) × Draw Unit Bytes State S`, sampling the honest wallet's 8-attempt 32-byte `getrandom` seeds `seeds` and prover coin tapes `rc` jointly with `Draw` and preserving the exact F2 marginal (`uploadSeedLaw_draw_mass`, `unifiedSeedMass_f2_eq`) and zero-overhead F1 transfer (`uploadSeedLaw_campaignMass_param_le`, `unifiedSeedMass_f1_param_le`). In `E2ETheoremB4Run.lean`, `honestWalletModelProg` executes the translated wallet prover from the exact `(seeds, rc, store)` used by F2's `Fwallet`. On any sample where the drawn seed keys are fresh against the initial store and all prover tapes are non-zero (`KeysFresh (seen s0) K ∧ AllBatchNonZeroTape0 K rc`), `honestWalletModelProg_sync_Fwallet` proves that F1 and F2 produce identical wallet replies, identical updated stores, and identical call-index transitions.
- **Single Pool outcome and shared `nPre` history**: `UnifiedAdversary4.withPreHistory` prepends the `nPre` prior-chain rounds directly into the adversary tree before the `nCamp` campaign rounds, so both F1 (`driver4`) and F2 (`toOwnDriver4`) execute the same `nPre + nCamp = b.submissions` submissions (`1 ≤ nCamp`). On every `.submitPool` node, F2 runs the Pool canonical program via `progBindDriver` and branches on the exact Pool outcome `(sc, ans)` where `sc = callSucceededBool pool c ans`, eliminating the `callSucceededBool` versus `rustVerdict` divergence of Finding B3-3. `driver4_sync_with_fnGame_of_fresh_nz` proves exact lockstep correspondence between the F1 `ShaFrame` trace and F2's `fnGame` / `fnLog` trace on `KeysFresh ∧ AllBatchNonZeroTape0`, whose complement probability is bounded by `freshNzFailBound b.calls (seen s0).card` (`unifiedSeedMass_not_fresh_nz_le`).
- **Proved SHA-256 charge without double-counting**: `honestWalletModelProg_reads_le` derives the worst-case per-honest-call SHA-256 query count from `native_read_envelope` (provider read cap `25,361,990`), `queries_walletPostProg7_le` (post-processing cap `3,062,752`), and the 8 `cwsAddr` queries across the 8 retry attempts of `honestCallGuarded21`, giving `honestCallShaCap = 28,424,750` (a proved 8-attempt upper bound covering the audit's single-attempt calculation of `786,507`). `driver4_sha_budget_le` proves directly from `hC : OwnInClass` that `(eval H driver4).1.length ≤ b.work + honestCallShaCap * b.calls` and `verifierInvocations ≤ b.submissions`, removing `hCaps` and the `2*kP + 1585*kV` double-count because `toOwnDriver4` already charges Pool and verifier SHA-256 queries into `b.work`.

### 12.2 Unspent honest-note theft including key recovery (`E2ETheoremB4TheftModel`, `E2ETheoremB4TheftStep`, `E2ETheoremB4Theft`, `E2ETheoremB4`)

In Theorem B3, `unspentTheftWin` subtracted `ExtractedHonestKeyHit`, which excised key-recovery theft of unspent honest notes (Finding B3-5), and retained a manual `(HonestCall.visible L)[k]?` alignment conjunct. Theorem B4 removes both:

- **Unweakened Pool theft event (`E2EPoolHonestNoteTheft4`)**: Defined in `E2ETheoremB4.lean`, `E2EPoolHonestNoteTheft4 keys calls L` holds whenever a committed Pool terminal instruction `t ∈ calls` loads valid `inputs` whose statement image is not in `honestBook L`, and whose nullifier matches either an honest payment in `honestBook L` (redirected honest payment) or `R0P.nullifierHash k salt` for any honest user key `k ∈ keys` and any `salt` (unspent honest note, including theft by spending-key recovery). Neither `¬ ExtractedHonestKeyHit` nor any manual log-alignment conjunct appears in the event.
- **Lifted real-wallet HVZK swap (`E2ETheoremB4TheftModel.lean`)**: `honest_note_theft_table_wallet_7_shared`, `honest_note_theft_wallet7_compiled_shared`, and `honest_note_theft_wallet7_averaged_public_aux_shared` lift the full `kLive = 7` real-wallet HVZK simulation swap (`Fwallet` + `MultiTable` + `walletPostProg7Map`) from `RedirectContract` (`firstContactPos`) to `HonestNoteTheftContractFor` (covering all `≤ b.submissions` fresh accepted submissions without `ownBook` exclusion).
- **Multi-submission extraction and KDF/Poseidon2 reduction (`E2ETheoremB4TheftStep.lean`, `E2ETheoremB4Theft.lean`)**: Because an attacker may submit multiple valid proofs before spending an unspent honest note, `allAcceptedScan` runs the chronological extractor across every accepted submission in the simulated journal (`≤ b.submissions`), proving total extractor KDF queries `≤ 101 * b.submissions` (`allAcceptedScan_count`) and total extractor Poseidon2 permutations `≤ 8000 * b.submissions`. `observe_theft_pk_abstract_step_counted` and `honest_note_theft_repaired_poseidon_counted` combine the lifted HVZK swap, adopted HKDF-SHA256 key independence (`epsHKDFKeyIndepSha256 NU t Q_hkdf`), `KDFRandomOracle` at `QA + 101 * b.submissions`, and `Poseidon2CR4Bound` at `poseidonBudgetTheft Q_P_adv Q_P_hon b.submissions = Q_P_adv + Q_P_hon + 8000 * b.submissions`.
- **Pool-to-F2 bridge (`E2ETheoremB4.lean`)**: `e2e_pool_honest_note_theft4_imp_contract` uses `driver4_sync_with_fnGame_of_fresh_nz`, `shared_receipt`, and `frame_returnedRecords_singleton` to prove that on `KeysFresh ∧ AllBatchNonZeroTape0`, `E2EPoolHonestNoteTheft4` on `driver4`'s `extractedPoolCalls` implies `HonestNoteTheftContractFor` on `fnLog`, with zero manual alignment premises. `theoremB4_unified` and `theoremB4_inMemory` combine this bound with `theoremA3_imp_badExtract_or_coll_direct` by one union bound on `unifiedSeedMass`.

### 12.3 Re-running every `AuditB3Probes` check on Theorem B4 (`proofs/end-to-end/audit/AuditB4Probes.lean`)

Every machine-checked probe in `AuditB3Probes.lean` was re-run against Theorem B4 in `proofs/end-to-end/audit/AuditB4Probes.lean` (compiled cleanly with exit 0 and zero forbidden axioms):

| `AuditB3Probes` finding | `AuditB4Probes` theorem | Result on Theorem B4 |
|---|---|---|
| Probe 1 (`b3_zero_rounds_makes_bad_false`, B3-4) | `b4_zero_rounds_excluded` | **No longer goes through**: `1 ≤ nCamp` and `b.submissions = nPre + nCamp` refute `nPre = 0 ∧ nCamp = 0` and force `1 ≤ b.submissions`. |
| Probe 2 (`b3_noopCall_silences_callThenSubmit`, B3-3 / B3-4) | `b4_callThenSubmit_syncs_and_emits_call` | **No longer goes through**: `honestCall` is removed; `callThenSubmit4` executes `honestWalletModelProg` in lockstep with `Fwallet` (`driver4_sync_with_fnGame_of_fresh_nz`) and emits the terminal call into `extractedPoolCalls`. |
| Probe 3 (`b3_verdict_divergence_reachable`, B3-3) | `b4_same_pool_outcome_no_divergence` | **No longer goes through**: for every `.submitPool` round, F1 and F2 branch on the identical Pool outcome `sc = callSucceededBool pool c ans`, producing identical submitted call logs. |
| Probe 4 (`b3_extractedHonestKeyHit_silences_unspentTheft`, B3-5) | `b4_key_recovery_unspent_theft_in_bad_event` | **No longer goes through**: a committed Pool spend of an unspent honest note (`R0P.nullifierHash k salt` for `k ∈ keys`) produced by a key-recovering attacker satisfies `E2EPoolHonestNoteTheft4` unconditionally, with no `¬ ExtractedHonestKeyHit` exclusion. |
| Probe 5 (`b3_nu_zero_hypotheses_false`, B3-1) | `b4_nu_zero_excluded` | **No longer goes through**: `1 ≤ NU` directly excludes `NU = 0`. |
| Parameter wiring check (B3-8) | `b4_sha_and_poseidon_budget_wiring` | **Verified**: `honestCallShaCap = 28,424,750`, `poseidonBudgetUnified4 = poseidonBudgetUnified`, and `poseidonBudgetTheft Q_P_adv Q_P_hon kV = Q_P_adv + Q_P_hon + 8000 * kV`. |
| Uncounted Poseidon2 check (B3-8 `O-prob`) | `b4_uncounted_poseidon_o_prob_still_applies` | **Still applies (honest open `O-prob`)**: re-verifies `ownDriver_within_uncounted_poseidon_witness`, showing that `OwnDriver.Within` cannot syntactically prevent arbitrary Lean continuations from evaluating `R0P.poseidonPermutation`, so `Q_P_adv` remains an explicit numeric resource input (`O-prob`). |

### 12.4 Theorem B4 bound, reference evaluation, and open boundaries (`B3-6`, `B3-7`, `B3-8`)

In `theoremB4_unified` and `theoremB4_inMemory`, with `Q := b.work + honestCallShaCap * b.calls`, `kV := b.submissions = nPre + nCamp`, `Q_P_tot := poseidonBudgetUnified4 Q_P_adv Q_P_hon b.submissions b.submissions`, and `Q_P_theft := poseidonBudgetTheft Q_P_adv Q_P_hon b.submissions`:

- **Exact bound (`b4ExactBound`)**:
  `((Q + kV) / 2^100 + epsP2Coll Q_P_tot) + ((b.work + b.submissions + b.calls) / 2^100 + epsB4 NU (QA + 101 * b.submissions) + epsP2Coll Q_P_theft + epsHKDFKeyIndepSha256 NU t Q_hkdf + freshNzFailBound b.calls (seen s0).card)`.
- **Simplified D4 bound (`b4D4Bound`, when `NU ≤ 2^20` and `Q_P_theft ≤ 2^114`)**:
  `((Q + kV) / 2^100 + epsP2Coll Q_P_tot) + (((b.work + b.submissions + b.calls) + ((QA + 101 * b.submissions + 1) / 2^115 + 3 * Q_P_theft / 2^34)) / 2^100 + epsHKDFKeyIndepSha256 NU t Q_hkdf + ((7814 / 10^6) * b.calls) / 2^100)`.
- **Concrete evaluation at reference parameters** (`b.work = 2^64`, `b.submissions = 2^20`, `b.calls = 2^20`, `NU = 2^20`, `QA = 2^64`, `Q_P_adv = 2^64`, `Q_P_hon = 2^64`, `t = 2^64`, `Q_hkdf = 2^64`, `seenCard = 0`):
  - F1 SHA-256 term `(Q + kV) / 2^100`: `1.455194 × 10^-11` (`≈ 2^-36.000`; the honest-call charge `28,424,750 * 2^20 / 2^100 = 2.351240 × 10^-17 ≈ 2^-55.239` adds less than `2^-19` relative to `2^64 / 2^100`).
  - F2 SHA-256 term `(b.work + b.submissions + b.calls) / 2^100`: `1.455192 × 10^-11` (`≈ 2^-36.000`).
  - HKDF-SHA256 PRF term `NU * 4 * (t + Q_hkdf) / 2^128`: `4.547474 × 10^-13` (`= 2^-41.000`).
  - Poseidon2 CR4 D4 term `3 * Q_P_theft / 2^134`: `5.082198 × 10^-21` (`≈ 2^-67.415`).
  - Synchronisation complement D4 term `(7814 / 10^6) * b.calls / 2^100`: `6.463589 × 10^-27` (`≈ 2^-87.000`).
  - KDF-ROM D4 term `(QA + 101 * b.submissions + 1) / 2^215`: `3.503246 × 10^-46` (`≈ 2^-151.000`).
  - Total `b4D4Bound` (including `epsP2Coll Q_P_tot < 2^-118`): **`2.955860 × 10^-11` (`≈ 2^-34.978`)**, dominated by the `2 * 2^64 / 2^100 = 2^-35` SHA-256 query terms.
- **Explicit open residuals carried by Theorem B4**:
  1. `Q_P_adv` (`O-prob`, B3-8): width-16 Poseidon2 permutation calls inside arbitrary Lean adversary continuations are not syntactically enforced by `OwnDriver.Within` (`AuditB4Probes.b4_uncounted_poseidon_o_prob_still_applies`); closing this requires instrumenting non-KDF Poseidon2 calls in the adversary interface.
  2. `Q_P_hon`, `t`, `Q_hkdf` (`O-other`, B3-8): explicit numeric resource inputs representing honest provers' Poseidon2 evaluations and the adversary's RAM time and HKDF queries for the adopted HKDF-SHA256 PRF bound (`epsHKDFKeyIndepSha256`).
  3. Chain-adaptive honest schedules (`M-F2-2`, B3-7) and multi-instruction transactions per slot (`CampaignValidatorRunner`, B3-6 / B3-7): explicitly out of scope for Theorem B4.

### 12.5 Real-shaped full-hypothesis witnesses (`E2ETheoremB4NonVacuityA3`, `E2ETheoremB4NonVacuity`, Finding B3-1)

Two compiled modules (`NONVACUOUS=RELATIVE`, matching `E2ETheoremA2NonVacuity`) instantiate every hypothesis of `theoremA3` and `theoremB4_inMemory` (and therefore `theoremB4_unified`) on a concrete 3-round native-SOL witness (`nPre = 1`, `nCamp = 2`, `NU = 2`):

- **Scenario**: Round 0 (`nPre = 1`) executes an honest deposit (`cDep`, `AS8D`) crediting `vault` from `5,890,880` to `6,890,880` lamports while debiting System-owned `payer` by `5,000` lamports, reaching the post-prefix state `initialState H` with `NativeVaultShape pool` and balance `≥ 890,880`. During the campaign (`nCamp = 2`), user 0 performs one honest wallet payment (`.call req0 true`, `b.calls = 1`, with row 0's `anchor_root` depending on `R0P.ownerKey (key i 0)` and `nullifier = R0P.nullifierHash (key i 0) witnessSalt0`) and submits withdrawal `cWdr` (`ASQ8`, debiting `vault` to `4,890,880 ≥ 890,880` and crediting `dest` to `3,000,000`), while the attacker submits `cRej` (`[0, 0, 0, 0]`, rolling back via `FeeRollback43`), and user 1 holds an unspent honest note (`NU = 2`).
- **Premises discharged unconditionally in `E2ETheoremB4NonVacuityA3.lean` and `E2ETheoremB4NonVacuity.lean`**: `1 ≤ NU` (`1 ≤ 2`), `1 ≤ nCamp` (`1 ≤ 2`), `b.submissions = nPre + nCamp` (`3 = 1 + 2`), all budget inequalities (`hw`, `hs`, `hc`, `hc1`, `NU ≤ 2^20`, `Q_P_theft ≤ 2^114`), `hFullDrvEq`, `hDomV`, `hdom`, Row 1 `PreprocessFeePayerOwnerRow`, `preprocess13`, `FailedTransactionRow43`, `hNatRent`, `hNatInit` at the reachable post-prefix state `initialState H` (`threeRoundRunner_preserves_vault_init` / `threeRoundRunner4_preserves_vault_init`), `hReduceColl`, `hA_avail`, `hdistinct`, `hwt`, `het`, `hmu`, `hnu`, `hguards`, `hC : OwnInClass` (from `hNoLoadDep`, `hNoLoadRej`, `hWdrDepth`), `hWithin` (`QA = 0`), `hKey`, `hRowKey`, `hViewIndep`, `hPlanOf`, `hSaltsOf`, `HKDFKeyIndependence` (`Phi_real = Phi_ideal`), `InterpOK` (`GSConcreteInterpolation.initial_exists`), and `inMemoryPairKeyStore` (`wc` and `hseen0`).
- **Premises retained openly as relative hypotheses**: opaque Aeneas Rust/SDK/prover external rows (`ContractAny`, `ContractReserve`, `borrow`, `deref`, `rows`, `contents_exact` through `havail8`), `hreturned` (`I3.CompileReturn32`), opaque `load_terminal_inputs_v1` / `stage2Reads` properties of the three payloads (`hNoLoadDep`, `hNoLoadRej`, `hWdrDepth`), committed-root `AdoptedRootRows`, runtime boundary Rows 2–4 (`hPoolExec`, `hRetAttr`, `hCopyVis`), and adopted cryptographic assumptions (`Poseidon2CR3Bound`, `KDFRandomOracle`, `Poseidon2CR4Bound`).

### 12.6 Single-file compilation and `#print axioms` audit receipts (Theorem B4)

Every module below compiled individually in dependency order on a dedicated Linux x86_64 build host with Lean 4.36.0-rc2 (`-j3`, `-M7000`, inside a cgroup scope with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, at most two Lean processes) against the single pinned `1b85fbcc301` HVZK object set. Every target exited with code 0, zero swaps, zero warnings, and zero forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`).

| Target module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (prefix) | Headline `#print axioms` |
|---|---:|---:|---:|---:|---|---|
| `E2ETheoremB4Oracle` | 0 | 2.96 | 6,552,764 | 0 | `1531caf44054722a` | `uploadSeedLaw_draw_mass`, `uploadSeedLaw_real_mass`, `uploadSeedLaw_campaignMass_param_le`, `unifiedSeedMass_mono`, `unifiedSeedMass_union_le`, `uploadSeedLaw_not_fresh_nz_le`: 3 each; `unifiedSeedMass_f2_eq`, `unifiedSeedMass_f1_param_le`, `unifiedSeedMass_not_fresh_nz_le`: 5 each (0 forbidden) |
| `E2ETheoremB4Run` | 0 | 7.62 | 7,030,536 | 0 | `49537dc3d2e37aed` | `honestCallShaCap_eq`: 1; `honestWalletModelProg_reads_le`: 12; `honestWalletModelProg_sync_Fwallet`: 28; `idleNoopCall_zero_reads`: 59; `driver4_sha_budget_le`: 68; `driver4_sync_with_fnGame_of_fresh_nz`: 84 (0 forbidden) |
| `E2ETheoremB4TheftModel` | 0 | 8.43 | 6,885,424 | 0 | `298f79906f45fb90` | `honest_note_theft_table_wallet_7_shared`: 3; `honest_note_theft_wallet7_compiled_shared`, `honest_note_theft_wallet7_averaged_public_aux_shared`: 44 each (0 forbidden) |
| `E2ETheoremB4TheftStep` | 0 | 5.07 | 6,881,872 | 0 | `77c69748eabe04cd` | `allAcceptedScan_count`, `allAcceptedScan_covers_candidate`, `theftPacketCollision_global`, `common_theft_packet_bound_dep_split`: 3 each; `abstract_theft_pk_chronological_witness_bound`: 13; `observe_theft_pk_abstract_step_counted`: 29 (0 forbidden) |
| `E2ETheoremB4Theft` | 0 | 6.86 | 7,097,032 | 0 | `6cbc4b04cae53d16` | `escape_le_walletMargin_b4`, `epsB4_add_epsP2Coll_split_le_d4_b4`: 3 each; `honest_note_theft_repaired_poseidon_counted`: 44 (0 forbidden) |
| `E2ETheoremB4` | 0 | 6.45 | 7,134,960 | 0 | `ba45a392e8d5111d` | `e2e_pool_honest_note_theft4_imp_contract`: 91; `theoremB4_unified`, `theoremB4_inMemory`: 114 each (standard Lean + opaque Aeneas/SDK externals; 0 forbidden) |
| `audit/AuditB4Probes` | 0 | 3.42 | 7,069,924 | 0 | `af2534a08d52fd5b` | `b4_sha_and_poseidon_budget_wiring`: 1; `b4_zero_rounds_excluded`, `b4_nu_zero_excluded`: 2 each; `b4_key_recovery_unspent_theft_in_bad_event`: 22; `b4_uncounted_poseidon_o_prob_still_applies`: 59; `b4_same_pool_outcome_no_divergence`: 75; `b4_callThenSubmit_syncs_and_emits_call`: 91 (0 forbidden) |
| `E2ETheoremB4NonVacuityA3` | 0 | 2.05 | 5,491,112 | 0 | `1884b2d58363063e` | `threeRoundRunner_preserves_vault_init`: 14; `nonvacuity_theoremA3_three_round`: 89 (0 forbidden) |
| `E2ETheoremB4NonVacuity` | 0 | 4.75 | 7,137,676 | 0 | `acc345c71f9c68ef` | `nonvacuity_theoremB4_inMemory_three_round`: 114 (standard Lean + opaque Aeneas/SDK externals; 0 forbidden) |

---

## 13. Theorems A4 and B5 — Audit B4 Repair (`e2e-repair-b4`)

Status: **COMPLETE (PROVED AND COMPILED)** on branch `e2e-repair-b4` against the frozen HVZK release pin (`1b85fbcc301`, native SOL vaults only, soundness only). Twelve new Lean modules (`E2EBoundedCollision.lean`, `E2ETheoremB5TheftModel.lean`, `E2ETheoremB5Scan.lean`, `E2ETheoremB5TheftStep.lean`, `E2ETheoremB5Theft.lean`, `E2ETheoremA4.lean`, `E2ETheoremB5Run.lean`, `E2ETheoremB5.lean`, `E2ETheoremB5RealCompile.lean`, `E2ETheoremB5NonVacuityA4.lean`, `E2ETheoremB5NonVacuity.lean`, and `audit/AuditB5Probes.lean`) compiled individually on a dedicated Linux x86_64 build host (`-j3`, `-M7000`, `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`) against the single pinned `1b85fbcc301` HVZK object set with exit code 0, zero swaps, zero warnings, and zero forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`). All prior `E2ETheoremA3.lean` and `E2ETheoremB4*.lean` files remain untouched.

### 13.1 Before / after summary per `AUDIT-B4.md` finding

| AUDIT-B4 Finding | Status | Before (`theoremA3` / `theoremB4_*` / §12) | After (`theoremA4` / `theoremB5_*` / §13) | Honest remaining boundary (`proved` / `assumed` / `open`) |
|---|---|---|---|---|
| **1. Collision assumption & salt quantifier** (`distinctKeyBranch`, `allTargets`, free `collFoundA` + `hReduceColl`, `theftPacketCollision`) | **Repaired (contract scoped to protected notes + bounded search)** | `E2EPoolHonestNoteTheft4` quantified `∃ salt : Key` over the full output-sized space (`AuditB4Indep.allTargets`); `theftPacketCollision` absorbed the entire distinct-key simulated win branch without searching (`AuditB4Indep.distinctKeyBranch`); F1 took a free predicate `collFoundA` and uncharged hook `hReduceColl`. | `E2EBoundedCollision.lean` defines explicit finite-log collision search (`Bounded.Queries`, `Bounded.search`, `Bounded.sound`, `Bounded.complete`, `Bounded.wins`, `Bounded.CollisionBound`). `E2EPoolHonestNoteTheft5` restricts protected notes to the finite explicit list `keys.2 = protectedInputs sched extra` (eliminating `∃ salt : Key`; `AuditB5Probes.unlisted_salt_no_theft_b5`). Both F1 same-note double spend (`f1CollisionStrategy`, width 3, allowance `4*(nPre+nCamp)`) and F2 simulated theft (`observeTheftCollisionStrategy5`, width 2, allowance `NU + 2*nNotes + 204*b.submissions`) explicitly reduce to `Bounded.wins` (collision **found** in the finite query log). `AuditB5Probes.absorption_probe_fails_zero_allowance_b5` and `absorption_probe_fails_injective_b5` prove `distinctKeyBranch` fails on B5. | **Assumed (`S`)**: `Bounded.CollisionBound` on `f1CollisionStrategy` and `observeTheftCollisionStrategy5`, `KDFRandomOracle`, and `HKDFKeyIndependence`. **Open (`O-prob`)**: verifying that the supplied external resource parameters `(Q_P_adv, Q_P_hon)` upper-bound uncounted pure-continuation Poseidon2 evaluations remains an explicit `O-prob` obligation (`ownDriver_within_uncounted_poseidon_witness`). Scope change recorded: protected notes are explicitly `honestBook ∪ protectedInputs sched extra`, not arbitrary unlisted salts. |
| **2. Real non-vacuity witness** (`witnessImpossible` `0 = 1024`, `noFirstDepositLoad` `0 = 768`) | **Repaired (relative witness on real compiler & release account sizes)** | B4's witness used a stub row whose column 8 had length `0` while quantifying over `hreturned : CompileReturn32` (forcing `0 = 1024`, `AuditB4Indep.witnessImpossible`). A3/B4's `s0` left all account data empty (`0 = 768`, `AuditB4Indep.noFirstDepositLoad`). | `E2ETheoremB5RealCompile.lean` runs the actual frozen-release compiler `compile_pool_v1_pair_forest_withdrawal_merged_c1_v1` for arbitrary `(sk, salt : Key)` from `std : PTOP.R2L.Inhab3.StdRows3` alone: **proves** `I3.CompileReturn32` (discharging `hreturned` completely), **proves** column 8 length = `1024` (`realCompiledPayment_col8_length`), proves `traceInputKey = sk` and `traceInputSalt = salt`, and proves `realCompiledPayment_erase_factors_through_ownerKey` (discharging `hPlanOf`, `hSaltsOf`, `hViewIndep`, `hRowKey`). `E2ETheoremB5NonVacuityA4.lean` builds `s0_v5` with `384`-byte `master`, **`768`-byte `lane`**, `8,256`-byte `rootPage`, and `0`-byte `NativeVaultShape` `vault`, and instantiates every hypothesis of `theoremA4`. `E2ETheoremB5NonVacuity.lean` combines both to instantiate every hypothesis of `theoremB5_inMemory` / `theoremB5_unified` (`AuditB5Probes.b5_witness_column_eight_is_1024`, `b5_witness_release_account_sizes`). | **Relative (`NONVACUOUS=RELATIVE`, `O-ref` / `S`)**: `std : StdRows3` is separately proved satisfiable by `rows3_model` (`R2LInhab3Rows.lean`), while opaque Rust/SDK/prover externals, committed-root `AdoptedRootRows`, runtime boundary Rows 2–4, payload load/depth hypotheses (`hNoLoadDep`, `hNoLoadRej`, `hWdrDepth`), and bounded crypto assumptions remain explicit parameters. The 3-round runner remains single-instruction per slot with an abstract body rather than an executed end-to-end Agave deposit+withdraw binary replay (`O-ref`). |
| **3. `calls = []` under positive budgets** (`AuditB4Indep.stopped`, A3 zero rounds) | **Repaired (harmlessness + submitting nontriviality proved)** | `theoremA3` permitted `nPre = 0, nCamp = 0` under `1 ≤ k`; a `.stop` adversary in B4 produced `calls = []` without a formal harmlessness statement. | `theoremA4` adds explicit `1 ≤ nCamp` (closing A3's zero-round loophole). `E2ETheoremB5Run.lean` and `E2ETheoremB5.lean` prove both directions cleanly: (a) a `.stop` adversary emits `calls = []` (`stopped_adversary_calls_empty_b5`), `calls = []` implies `¬ E2EPoolHonestNoteTheft5` (`empty_calls_no_theft_b5`, `AuditB5Probes.b5_stopped_adversary_no_theft`), and zero Pool debits leave every native vault untouched (`theoremA4_no_pool_debits_harmless`); (b) every submitting adversary emits a nonempty `extractedPoolCalls` containing its terminal submission (`submitting_adversary_emits_terminal_b5`, `extractedPoolCalls_nonempty_iff`). | **Proved**: non-submitting adversaries are formally harmless (zero theft, zero vault debits); submitting adversaries have nonempty `calls`. Failed or non-terminal Pool submissions can still legitimately yield `calls = []` and zero theft. |
| **4. Synchronisation** (receipt correspondence vs whole-trace/store equality; `sc` ledger error) | **Repaired & ledger corrected** | `driver4_sync_with_fnGame_of_fresh_nz` proved only existential per-frame receipt membership; §12 overstated this as "identical stores" / "lockstep" and misdescribed `sc` as `callSucceededBool`. | `E2ETheoremB5Run.lean` strengthens synchronisation to `driver5_sync_sublist_of_fresh_nz`: on `KeysFresh ∧ AllBatchNonZeroTape0`, the ordered list of non-idle F1 verifier receipts `f1ReceiptVerdicts` is an ordered `List.Sublist` of `HonestCall.visible f2Log` (preserving order and multiplicity, not merely existential membership). `E2ETheoremB5.lean` proves `receipt_sublist_suffices_for_theft_transfer`: that ordered sublist relation is **sufficient** to transfer `E2EPoolHonestNoteTheft5` to `HonestNoteTheftContractFor` on `unifiedSeedMass` without requiring identical whole traces or store equality. Ledger corrected: `sc` is the `ShaCall Unit` returned by `preSelect`/`uadv`, not `callSucceededBool`. | **Proved**: ordered receipt-verdict `List.Sublist` holds on `KeysFresh ∧ AllBatchNonZeroTape0` and suffices for the probability transfer; whole-trace and store equality are neither claimed nor required. |
| **5. Pre-existing pools** (coverage of arbitrary reachable histories from deployment) | **Repaired** | `theoremA3` quantified over an assumed `L : Reached.PathLedger` without deriving `Reached.PathLedger` from the deployment-to-end history. | `E2ETheoremA4.lean` proves `pathLedger_of_deployed_history` (re-exported in `E2ETheoremB5.lean` as `theoremB5_derives_pathLedger`): for any Pool master initialised by a committed `AS8I` transaction `initTx` anywhere in `fullTs H = pre ++ initTx :: rest` (whether in the `nPre` prefix or in the `nCamp` campaign), `Reached.PathLedger` is **derived** from the history (combining `E2EHarvestOnPath` and `identify_any_slot` from `E2EHarvestAnySlot`). | **Proved** for every master whose `AS8I` initialisation appears in `fullTs H` (deployment-to-end history). **Open scope (`O-other`)**: a pool already live before `deployState` with no `AS8I` initialisation in `fullTs H` remains outside the covered history; `nPre` prefix rounds are still charged into `(b, Q)`. |
| **6. Metering & ledger arithmetic** (`Q_P_adv`, `Q_P_hon`, `t`, `Q_hkdf`; internal search queries; SHA cap split; F1 collision `< 2^-118` error) | **Repaired (explicit search allowances + arithmetic fixed; free external parameters kept explicit)** | Internal collision-search queries were not budgeted; §12.1 gave the wrong SHA cap split (`25,361,990 + 3,062,752`); §12.4 gave the wrong F1 collision inequality (`< 2^-118`). | Internal collision-search allowances are added explicitly: `f1CollisionAllowance nPre nCamp = 4 * (nPre + nCamp)` (`poseidonBudgetF1B5 = Q_P_adv + Q_P_hon + 8068 * (nPre + nCamp)`), and `theftCollisionAllowance NU nNotes kSub = NU + 2 * nNotes + 204 * kSub` (`poseidonBudgetTheftB5 = Q_P_adv + Q_P_hon + NU + 2 * nNotes + 8204 * kSub`). `honestCallShaCap_breakdown` (`AuditB5Probes.b5_sha_cap_breakdown`) proves the exact split `8 + 8 * 3,552,902 + (136 + 1,390) = 28,424,750`. `AuditB5Probes.b5_f1_collision_d4_gt_two_neg_118` proves `1 / 2^118 < epsP2Coll (2^64 + 2^64 + 8068 * 2^20) < 1 / 2^117` (`≈ 2^-117.415 > 2^-118`). | **Explicit inputs (`O-prob` / `O-other`)**: `Q_P_adv` (uncounted pure-continuation Poseidon2 calls), `Q_P_hon` (honest provers' Poseidon2 calls), `t` (adversary RAM time), and `Q_hkdf` (adversary HKDF queries) remain explicit numeric theorem inputs with their exact operational meaning; bounding them syntactically for arbitrary Lean continuations remains open. |
| **Whole-log `freshStatement` (`AuditB4Indep.laterCheck`) & frozen-pin caveats** | **Documented honestly (unchanged by design)** | `HonestBook` collects all parsed `.checked` statements across the whole log (`AuditB4Indep.laterCheck`); `SameHashBytes` and `ClaimsBoxOK` are neither adopted nor proved; duplicate-salt fake-payment issue sits on the frozen pin. | Unchanged in `theoremB5_*` and documented explicitly: `freshStatement` excludes statements authorised by an honest wallet check in the log; `SameHashBytes`, `ClaimsBoxOK`, chain-adaptive schedules (`M-F2-2`), multi-instruction transactions, SPL vaults, and SBF compiler refinement remain **open / out of scope**. | **Open (`O-ref` / `O-other`)**: recorded explicitly rather than hidden. |

### 13.2 Exact Theorem B5 bound and corrected reference evaluation

With `Q := b.work + honestCallShaCap * b.calls`, `honestCallShaCap = 8 + 8 * 3,552,902 + (136 + 1,390) = 28,424,750`, `kV := b.submissions = nPre + nCamp` (`1 ≤ nCamp`), `Q_P_f1 := poseidonBudgetF1B5 Q_P_adv Q_P_hon nPre nCamp = Q_P_adv + Q_P_hon + 8068 * (nPre + nCamp)` (including `f1CollisionAllowance = 4 * (nPre + nCamp)`), and `Q_P_theft := poseidonBudgetTheftB5 Q_P_adv Q_P_hon NU nNotes b.submissions = Q_P_adv + Q_P_hon + NU + 2 * nNotes + 8204 * b.submissions` (including `theftCollisionAllowance = NU + 2 * nNotes + 204 * b.submissions`):

- **Exact bound (`b5ExactBound`)**:
  `((Q + kV) / 2^100 + epsP2Coll Q_P_f1) + ((b.work + b.submissions + b.calls) / 2^100 + epsB4 NU (QA + 101 * b.submissions) + epsP2Coll Q_P_theft + epsHKDFKeyIndepSha256 NU t Q_hkdf + freshNzFailBound b.calls (seen s0).card)`.
- **Simplified D4 bound (`b5D4Bound`, when `NU ≤ 2^20` and `Q_P_theft ≤ 2^114`)**:
  `((Q + kV) / 2^100 + epsP2Coll Q_P_f1) + (((b.work + b.submissions + b.calls) + ((QA + 101 * b.submissions + 1) / 2^115 + 3 * Q_P_theft / 2^34)) / 2^100 + epsHKDFKeyIndepSha256 NU t Q_hkdf + ((7814 / 10^6) * b.calls) / 2^100)`.
- **Corrected reference evaluation** (`b.work = 2^64`, `b.submissions = nPre + nCamp = 2^20`, `b.calls = 2^20`, `NU = 2^20`, `nNotes = 2^20`, `QA = Q_P_adv = Q_P_hon = t = Q_hkdf = 2^64`, `seenCard = 0`):
  - `Q = 2^64 + 28,424,750 * 2^20 = 18,446,773,879,220,207,616` (wallet cap split: `8` upload + `8 * 3,552,902 = 28,423,216` provider + `136 + 1,390 = 1,526` postprocessing).
  - F1 SHA-256 term `(Q + kV) / 2^100`: `1.455194 × 10^-11`.
  - F2 SHA-256 term `(b.work + b.submissions + b.calls) / 2^100`: `1.455192 × 10^-11`.
  - HKDF-SHA256 PRF term `4 * NU * (t + Q_hkdf) / 2^128`: `4.547474 × 10^-13` (`= 2^-41`).
  - F1 Poseidon2 collision term `epsP2Coll Q_P_f1` (`Q_P_f1 = 2^65 + 8068 * 2^20`): `4.513898 × 10^-36` (`≈ 2^-117.415`; **strictly greater than `2^-118`** and less than `2^-117`, proved in `AuditB5Probes.b5_f1_collision_d4_gt_two_neg_118`).
  - F2 Poseidon2 collision term (`Q_P_theft = 2^65 + 8207 * 2^20`): exact `4.513898 × 10^-36` (`≈ 2^-117.415`); D4 bound `3 * Q_P_theft / 2^134 = 5.082198 × 10^-21` (`≈ 2^-67.415`).
  - Synchronisation complement: exact `4.484155 × 10^-44`; D4 bound `(7814 / 10^6) * b.calls / 2^100 = 6.463589 × 10^-27`.
  - KDF-ROM term: exact `4.276424 × 10^-50`; D4 bound `(QA + 101 * b.submissions + 1) / 2^215 = 3.503246 × 10^-46`.
  - Total `b5ExactBound` and `b5D4Bound`: **`2.955860 × 10^-11` (`≈ 2^-34.978`)** (dominated by the `2 * 2^64 / 2^100 = 2^-35` SHA-256 query terms).

### 13.3 Single-file compilation and `#print axioms` audit receipts (Theorems A4 & B5)

Every module below compiled individually in dependency order on a dedicated Linux x86_64 build host with Lean 4.36.0-rc2 (`-j3`, `-M7000`, inside a cgroup scope with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, at most two Lean processes) against the single pinned `1b85fbcc301` HVZK object set. Every target exited with code 0, zero swaps, zero warnings, and zero forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`).

| Target module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (prefix) | Headline `#print axioms` |
|---|---:|---:|---:|---:|---|---|
| `E2EBoundedCollision` | 0 | 1.87 | 5,238,852 | 0 | `4801a93dac7c75c7` | `complete`, `sound`, `empty`: `[propext, choice, Quot.sound]` (3 axioms each, 0 forbidden) |
| `E2ETheoremB5TheftModel` | 0 | 9.00 | 6,886,568 | 0 | `91da984ec409d10f` | `honest_note_theft5_table_wallet_7_shared`: 3; `honest_note_theft5_wallet7_compiled_shared`, `honest_note_theft5_wallet7_averaged_public_aux_shared`: 44 each (0 forbidden) |
| `E2ETheoremB5Scan` | 0 | 2.55 | 5,276,488 | 0 | `765d686007710ea7` | `theftCollisionQueries_charge_le`, `theftPacketWin5_imp_keyRec_or_boundedWins`: 3 each (0 forbidden) |
| `E2ETheoremB5TheftStep` | 0 | 4.92 | 6,868,612 | 0 | `a890ff9837a21627` | `observeTheftCollisionStrategy5_charge_le`, `common_theft5_packet_bound_dep_split`: 3; `abstract_theft5_pk_chronological_witness_bound`: 13; `observe_theft5_pk_abstract_step_counted`: 29 (0 forbidden) |
| `E2ETheoremB5Theft` | 0 | 7.31 | 7,092,060 | 0 | `4871a69e3b6fd04c` | `honest_note_theft_b5_bounded`: 44 (0 forbidden) |
| `E2ETheoremA4` | 0 | 3.35 | 5,936,308 | 0 | `0961dee7817dacf2` | `f1SpendQueries_charge_le`, `spentNotes_not_nodup_imp_boundedFound`: 3 each; `theoremA4_no_pool_debits_harmless`: 14; `pathLedger_of_deployed_history`: 80; `theoremA4`, `theoremA4_imp_badExtract_or_boundedWins`: 89 each (0 forbidden) |
| `E2ETheoremB5Run` | 0 | 5.83 | 6,954,972 | 0 | `203aca8dfc8a4245` | `honestCallShaCap_breakdown`: 1; `extractedPoolCalls_nonempty_iff`: 14; `stopped_adversary_calls_empty_b5`, `submitting_adversary_emits_terminal_b5`: 75 each; `driver5_sync_sublist_of_fresh_nz`: 84 (0 forbidden) |
| `E2ETheoremB5` | 0 | 6.93 | 7,134,376 | 0 | `9d82ad969e83fde4` | `empty_calls_no_theft_b5`: 1; `receipt_sublist_suffices_for_theft_transfer`: 64; `e2e_pool_honest_note_theft5_imp_contract`: 91; `theoremB5_unified`, `theoremB5_inMemory`: 114 each (0 forbidden) |
| `E2ETheoremB5RealCompile` | 0 | 4.03 | 7,147,132 | 0 | `e44f04cbc68262e2` | `realCompiledPayment_compileReturn32`, `realCompiledPayment_col8_length`, `realCompiledPayment_traceInputKey`, `realCompiledPayment_traceInputSalt`, `realCompiledPayment_erase_factors_through_ownerKey`: 14 each (standard + Rust slice/vec externals; 0 forbidden) |
| `E2ETheoremB5NonVacuityA4` | 0 | 2.49 | 5,901,292 | 0 | `d4df59644693fbd0` | `s0_v5_master_len`, `s0_v5_lane_len_after_fee`, `s0_v5_page_len`, `s0_v5_vault_init`: 4 each; `nonvacuity_theoremA4_release_sized`: 89 (0 forbidden) |
| `E2ETheoremB5NonVacuity` | 0 | 4.64 | 7,116,980 | 0 | `11905b2d93f7f96b` | `witnessSched5_returned`, `witnessSched5_col8_length`: 14 each; `nonvacuity_theoremB5_real_release`: 114 (standard + opaque Aeneas/SDK externals; 0 forbidden) |
| `audit/AuditB5Probes` | 0 | 3.26 | 7,075,416 | 0 | `a27a49f32cd9ca0f` | `b5_sha_cap_breakdown`: 1; `bounded_wins_forces_explicit_pair_b5`, `absorption_probe_fails_injective_b5`, `absorption_probe_fails_zero_allowance_b5`, `absorption_probe_distinct_keys_require_hash_eq_b5`, `b5_f1_collision_d4_gt_two_neg_118`: 3 each; `b5_witness_release_account_sizes`: 4; `b5_witness_column_eight_is_1024`: 14; `unlisted_salt_no_theft_b5`: 15; `b5_stopped_adversary_no_theft`: 75 (0 forbidden) |

---

## 14. Post-AUDIT-B5 witness and headline repair (`e2e-witness`, Theorems A5 and B6)

Status: **COMPLETE (proved and compiled)** on branch `e2e-witness` (branched from `e2e-sound` `f0b95893f1d`), targeting the frozen HVZK release pin (`1b85fbcc301`), soundness only (F1 funds + F2 knowledge soundness), native SOL vaults only. All prior headline theorems (`theoremA4`, `theoremB5_unified`, `theoremB5_inMemory`) and prior witness modules (`E2ETheoremB5NonVacuityA4.lean`, `E2ETheoremB5NonVacuity.lean`) are retained unchanged.

This lane closes both confirmed findings from `docs/end-to-end/AUDIT-B5.md` and refutes all three obstruction theorems proved in `proofs/end-to-end/audit/AuditB5Indep.lean`:

1. Replaced `threeRoundRunner` and `s0_v5` with a Pool-executing validator runner (`poolExecRunner`) that runs `processTraceAt7S solanaSpec` and updates physical accounts via `fold32`, paired with an initial state (`s0_v6`) that satisfies `PoolTreeStateInv` and carries all five release account sizes `{0, 208, 384, 768 x 8, 8256}` (`proofs/end-to-end/E2EPoolExecWitness.lean`).
2. Built Pool-executing witnesses for `theoremA4`, `theoremA5`, `theoremB5_inMemory`, and `theoremB6_inMemory` in which an `AS8D` deposit and an `ASQ8` withdrawal genuinely commit, every query count is strictly positive, and `Phi_real` is the real HKDF-SHA256 wallet key law (`realWalletPhi6`, proved distinct from `Phi_ideal`) (`proofs/end-to-end/E2ETheoremA4WitnessV6.lean`, `proofs/end-to-end/E2ETheoremB5WitnessV6.lean`, `proofs/end-to-end/E2ETheoremB6WitnessV6.lean`).
3. Discharged `frameFacts` completely via `concrete_tx` (`pathLedger_of_deployed_history_no_frameFacts`) and added `SourceStart` explicitly to the new headline theorems `theoremA5`, `theoremB6_unified`, and `theoremB6_inMemory` (`proofs/end-to-end/E2ETheoremA5.lean`, `proofs/end-to-end/E2ETheoremB6.lean`).
4. Re-ran all three `AuditB5Indep` obstruction probes against `poolExecRunner`, `s0_v6`, and the V6 witnesses in `proofs/end-to-end/audit/AuditB6Probes.lean`, proving that none of them apply.

### 14.1 Before and after per `AUDIT-B5.md` finding

| `AUDIT-B5.md` finding | Status | Before (`e2e-repair-b4`, `92380c2e603`) | After (`e2e-witness`) | Honest classification |
|---|---|---|---|---|
| **1a. `s0_v5_no_poolTreeStateInv` and `s0_v5_data_len_ne_208`** (`AUDIT-B5.md` §1.3 item 2, `AuditB5Indep.lean`) | **Closed (proved)** | `s0_v5` had only one 768-byte lane account (`ks.lane`) and byte lengths in `{0, 384, 768, 8256}` (no 208-byte marker account), so `PoolTreeStateInv` was refutable (`s0_v5_no_poolTreeStateInv`). | `s0_v6` (`E2EPoolExecWitness.lean`) initialises a 384-byte nonzero master (`"AS8M"`), eight distinct 768-byte Pool-owned lanes encoded via `laneBytes3` (`emptyLane12_decode`, `emptyTree12_valid`), an 8,256-byte root-history page, a 208-byte nonzero Pool-owned `Occupied` marker (`"ASNM"`), and a 0-byte rent-exempt Pool-owned vault. `s0_v6_poolTreeStateInv`, `s0_v6_after_fee_poolTreeStateInv`, `s0_v6_sizes`, `s0_v6_priorMarker_occupied`, and `AuditB6Probes.b6_refutes_s0_v5_no_poolTreeStateInv` prove `PoolTreeStateInv` before and after fee debit plus all five release sizes. | **Proved** unconditionally (7 axioms, 0 forbidden). |
| **1b. `no_committed_deposit_on_threeRoundRunner`** (`AUDIT-B5.md` §1.3 item 3, `AuditB5Indep.lean`) | **Closed (proved on `poolExecRunner`)** | `threeRoundRunner` modified only lamports (`creditVault` / `settleWithdraw`), leaving `copied_data` invariant on every account so no `AS8D` deposit could advance `PoolTreeStateInv`. | `poolExecRunner` executes `processTraceAt7S solanaSpec (envOf c.data) pool c.accounts c.data []` and updates physical accounts via `fold32 u s v w lp`. `poolExecRunner_deposit_commits` proves that `AS8D` commits with `rDep.post = fold32 ... logDep`. `AuditB6Probes.b6_refutes_no_committed_deposit` instantiates `concreteWritePost6` and a single `.WRITE` entry writing the 768-byte one-leaf lane from `exists_one_leaf_lane`, proving `PoolTreeStateInv` advances from `[]` to `[poolEmptyLeaf]` (`0 + 1 = 1`) with `(rDep.post (ks.laneKeys 0)).copied_data ≠ (rDep.pre (ks.laneKeys 0)).copied_data`. | **Proved** for `poolExecRunner` with concrete `WriteDataPostState` (`concreteWritePost6`) relative to the deposit trace hypothesis `hDepTrace : processTraceAt7S solanaSpec ... = .ok (.Ok (), logDep)` (`O-ref` for full unabstracted Agave SBF binary execution). |
| **1c. `no_committed_withdrawal_on_threeRoundRunner`** (`AUDIT-B5.md` §1.3 item 1, `AuditB5Indep.lean`) | **Closed (proved on `poolExecRunner`)** | `threeRoundRunner` could not create or write a 208-byte Pool-owned marker account, so no committed `ASQ8` withdrawal targeting `ks.pool` could satisfy `PoolRootEntrypoint8S`, forcing `committedNullifiersForMaster = []` and `E2EPoolHonestNoteTheft5 = False`. | `poolExecRunner_withdrawal_commits` proves that `cWdr` commits under `poolExecRunner` when `terminalCallSucceeded` and `processTraceAt7S solanaSpec` succeed, producing `rWdr.RootSuccess`, `rootNullifierForMaster ks.pool ks.master rWdr = some nWdr`, and `nWdr ∈ committedNullifiersForMaster` (`≠ []`). `AuditB6Probes.b6_refutes_no_committed_withdrawal` instantiates `concreteMarkerWritePost6 ks.pool` and a single `.WRITE` entry writing `concreteMarker208` at `mk := markerKey ks.pool ks.master nWdr`, proving `(rWdr.post mk).copied_data.deref.val.length = 208` and `Occupied ks.pool rWdr.post mk`. | **Proved** for `poolExecRunner` relative to the withdrawal trace hypothesis `hWdrTrace : processTraceAt7S solanaSpec ... = .ok (.Ok (), logWdr)` and accepting oracle `H0` (`hWdrSucc`). |
| **1d. Zero query counts (`t = Q_hkdf = QA = Q_P_adv = Q_P_hon = 0`) and `Phi_real = Phi_ideal`** (`AUDIT-B5.md` §1.4) | **Closed (proved)** | `nonvacuity_theoremB5_real_release` set `Phi_real := Phi_ideal` (making `epsHKDF = 0` trivial) and set `t = Q_hkdf = QA = Q_P_adv = Q_P_hon = 0`. | All four V6 witnesses (`E2ETheoremA4WitnessV6`, `E2ETheoremB5WitnessV6`, `E2ETheoremB6WitnessV6`) use strictly positive budgets everywhere: `NU = 2`, `nNotes = 2`, `nPre ∈ {1, 2}`, `nCamp = 2`, `ownQ = 1`, `Q ∈ {4762, 6349}`, `k ∈ {3, 4}`, `Q_P_ext = 34193`, `b.work = 1588`, `b.submissions ∈ {3, 4}`, `b.calls = 1`, `t = 1024`, `Q_hkdf = 8`, `QA = 1` (with `AuditB6Probes.b6_positive_query_counts_and_real_hkdf` proving `¬ OwnDriver.Within ... 0` while `OwnDriver.Within ... 1` holds), `Q_P_adv = 1`, and `Q_P_hon = 10000`. `Phi_real := realWalletPhi6` applies the exact FIPS 180-4 SHA-256 + RFC 5869 HKDF-SHA256 wallet key derivation matching `crates/aspis-pq-notes/src/kdf.rs`; `realWalletPhi6_ne_ideal` proves `realWalletPhi6 ≠ idealKeyProduct witnessBaseLaw6 2` symbolically. | **Proved** (`realWalletPhi6_ne_ideal`: 3 axioms; all 16 positive budgets and `¬ Within ... 0` proved). **Assumed (`S`)**: `HKDFKeyIndependence` on `realWalletPhi6` at `(NU = 2, t = 1024, Q_hkdf = 8)` is taken as the adopted named cryptographic assumption rather than instantiated from `Phi_real = Phi_ideal`. |
| **2. Omitted `SourceStart` and `frameFacts` on `pathLedger_of_deployed_history`** (`AUDIT-B5.md` §4.1) | **Closed (`frameFacts` discharged; `SourceStart` explicit in `theoremA5` / `theoremB6_*`)** | `pathLedger_of_deployed_history` required `SourceStart` and `frameFacts`, neither of which appeared in `theoremA4` or `theoremB5_unified`, and §13.1 item 5 did not list them. | `E2ETheoremA5.lean` proves `pathLedger_of_deployed_history_no_frameFacts`, **discharging `frameFacts` completely** from `AdoptedTxRows` and `AgaveExecutesPoolEntrypointRow` via `concrete_tx` (`E2EHarvestRoots.lean`). `theoremA5` (`E2ETheoremA5.lean`) and `theoremB6_unified` / `theoremB6_inMemory` (`E2ETheoremB6.lean`) add `SourceStart` explicitly to the headline statement and derive `Reached.PathLedger` from `fullTs H = pre ++ initTx :: rest` (including `initTx` inside `nPre`). `nonvacuity_theoremA5_pool_exec` and `nonvacuity_theoremB6_pool_exec` instantiate `theoremA5` and `theoremB6_inMemory` on a 4-round trace (`cInit` `"AS8I"`, `cDep` `"AS8D"`, `cWdr` `"ASQ8"`, `cRej` `[0, 0, 0, 0]`). | **Discharged (`frameFacts`)**: proved unconditionally from existing transaction rows. **Explicit headline premise (`SourceStart`)**: `boxFromVec`, `PreInitClean` on `pre`, and `hInitBody : indexedBodyRows` on `initTx` are now listed explicitly in `theoremA5`, `theoremB6_unified`, and `theoremB6_inMemory`. |
| **Remaining degenerate witness items noted in `AUDIT-B5.md` §1.4 and §2.2** | **Documented honestly (partially open)** | `witnessPlanOf5` used `Classical.choose`; `ownDrv` returned `.done none`; `witnessUadv5` ignored the honest reply; `Q_P_adv`, `Q_P_hon`, `t`, `Q_hkdf` remain free external resource inputs (`O-prob`). | `witnessUadv6` now performs an explicit SHA-256 query (`attQuery6`) and an explicit KDF query (`attKdfPoint6`, forcing `QA ≥ 1`), and `nonvacuity_theoremA5_pool_exec` / `nonvacuity_theoremB6_pool_exec` include a committed `AS8I` initialisation round exercising `SourceStart`. `witnessPlanOf6` still uses `Classical.choose` to invert `R0P.ownerKey`, `ownDrv` remains `.done none` on the witness, and external uncounted resource bounds (`Q_P_adv`, `Q_P_hon`, `t`, `Q_hkdf`) remain explicit theorem inputs. | **Relative (`NONVACUOUS=RELATIVE`) / Open (`O-prob`, `O-other`)**: documented explicitly below without overclaiming. |

### 14.2 Premise changes in Theorems A5 and B6 and the V6 witnesses

- **Removed / discharged in headline statements (`theoremA5`, `theoremB6_unified`, `theoremB6_inMemory`)**:
  - `frameFacts` (`RootCarrierFaithful` and `ZRowS` on `fullTs H`): **discharged** via `concrete_tx` in `pathLedger_of_deployed_history_no_frameFacts` (`E2ETheoremA5.lean`).
- **Added explicitly to headline statements (`theoremA5`, `theoremB6_unified`, `theoremB6_inMemory`)**:
  - `fullTs H = pre ++ initTx :: rest` and `SourceStart dc lc H pool token system master masterBytes (cellBytes1 ∘ dc) cellLamports rowsH initTx` (consisting of `boxFromVec`, `PreInitClean` on `pre`, and `hInitBody : indexedBodyRows` on `initTx`), enabling `theoremA5` and `theoremB6_*` to derive `Reached.PathLedger` directly from the deployment-to-end history (`sourceStartMasterBad_imp_theoremA3Bad`).
  - `theoremA4`, `theoremB5_unified`, and `theoremB5_inMemory` remain unchanged for backward compatibility.
- **Discharged in all four V6 witnesses (`E2ETheoremA4WitnessV6`, `E2ETheoremB5WitnessV6`, `E2ETheoremB6WitnessV6`) compared to V5**:
  - **Row 1 (`PreprocessFeePayerOwnerRow`)**, **`preprocess13`**, and **`FailedTransactionRow43`**: proved for `poolExecRunner` (`poolExecRunner_all_tx_preprocessing`).
  - **Row 2 (`AgaveExecutesPoolEntrypointRow`)** and **`RuntimeFaithfulPool33S`**: proved for `poolExecRunner` (`poolExecRunner_agaveExec_nonTerminal`, `poolExecRunner_runtimeFaithful`).
  - **`hNoLoadDep`** (`load_terminal_inputs_v1` fails on `AS8D`): proved from `cDep`'s `"AS8D"` magic bytes (`not_hasTerminalMagic_of_deposit`).
  - **`hNoLoadRej`** (`load_terminal_inputs_v1` fails on `rejectedPayload = [0, 0, 0, 0]`): proved directly (`processTraceAt7S_rejectedPayload_not_ok`, `poolExecRunner_rejected_rolls_back`).
  - **`hNatRent`** and **`hNatInit`** (`NativeVaultShape` and rent exemption on `s0_v6` and post-deposit state): proved from `s0_v6_vault_init` and `poolExecRunner_deposit_preserves_vault_init` (via `invocation_seq_solvency` and `debit_forces_terminal`).
- **Retained as explicit relative parameters (`NONVACUOUS=RELATIVE`) in V6 witnesses**:
  - Opaque Aeneas Rust/SDK/prover externals and compiler/library rows (`std : StdRows3`, 23 prover/allocator/guard rows, `ContractAny`, `ContractReserve`, `borrow`, `deref`, `rows : DoubleSpendRowsE2E`).
  - Committed-root `AdoptedRootRows` (`hRoots`), CPI attribution/readback Rows 3–4 (`hRetAttr`, `hCopyVis`), `hPayerPres`, `hWdrDepth`, and concrete `processTraceAt7S solanaSpec` execution-log hypotheses (`hDepTrace`, `hWdrTrace`, plus `hInitTrace` and `hSrcStart` in the 4-round A5/B6 witnesses).
  - Named bounded cryptographic assumptions (`Bounded.CollisionBound` for F1 and F2, `KDFRandomOracle` at `QA + 101 * b.submissions`, and `HKDFKeyIndependence` on `realWalletPhi6` at `(NU = 2, t = 1024, Q_hkdf = 8)`).
- **Unchanged open items (from prior sections)**:
  - `SameHashBytes` and `ClaimsBoxOK` remain unproved and unadopted (13 December owner decision).
  - Whole-log `honestBook` exclusion (`AuditB5Indep.laterCheck_b5`), chain-adaptive schedules (`M-F2-2`), multi-instruction transactions, SPL vaults, pre-existing pools with no `AS8I` in `fullTs H`, SBF compiler refinement, and syntactic metering of uncounted pure-continuation Poseidon2/HKDF work (`O-prob`) remain open.

### 14.3 Single-file compilation and `#print axioms` audit receipts (`e2e-witness`)

Every module below compiled individually in dependency order on a dedicated Linux x86_64 build host with Lean 4.36.0-rc2 (`-j3`, `-M7000`, inside a cgroup scope with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, at most two Lean processes) against the single pinned `1b85fbcc301` HVZK object set. Every target exited with code 0, zero swaps, zero warnings, and zero forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`).

| Target module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (prefix) | Headline `#print axioms` |
|---|---:|---:|---:|---:|---|---|
| `E2ETheoremA5` | 0 | 2.46 | 5,877,604 | 0 | `956f0261222aeacf` | `sourceStartMasterBad_imp_theoremA3Bad`: 80; `pathLedger_of_deployed_history_no_frameFacts`, `theoremA5`: 89 each (0 forbidden) |
| `E2ETheoremB6` | 0 | 5.63 | 7,118,280 | 0 | `3e6cbea8e7f5f97d` | `theoremB6_unified`, `theoremB6_inMemory`: 114 each (0 forbidden) |
| `E2EPoolExecWitness` | 0 | 5.12 | 5,979,372 | 0 | `9d4892b135140a4e` | `emptyTree12_valid`, `emptyLane12_decode`, `exists_one_leaf_lane`, `realWalletPhi6_ne_ideal`: 3 each; `s0_v6_sizes`, `s0_v6_vault_init`, `s0_v6_priorMarker_occupied`: 4 each; `s0_v6_poolTreeStateInv`, `s0_v6_after_fee_poolTreeStateInv`: 7 each; `poolExecRunner_runtimeFaithful`, `poolExecRunner_agaveExec_nonTerminal`, `poolExecRunner_all_tx_preprocessing`, `poolExecRunner_deposit_commits`, `poolExecRunner_withdrawal_commits`, `processTraceAt7S_rejectedPayload_not_ok`, `poolExecRunner_rejected_rolls_back`: 62 each; `poolExecRunner_deposit_preserves_vault_init`: 89 (0 forbidden) |
| `E2ETheoremA4WitnessV6` | 0 | 3.13 | 5,923,232 | 0 | `9c9caaac04d571fa` | `threeRoundSelect6_budgets`, `fourRoundSelect6_budgets`: 59 each; `nonvacuity_theoremA4_pool_exec`, `nonvacuity_theoremA5_pool_exec`: 89 each (0 forbidden) |
| `E2ETheoremB5WitnessV6` | 0 | 5.61 | 7,144,604 | 0 | `3a0ecdd4082f8313` | `witnessSched6_returned`, `witnessSched6_col8_length`: 13 each; `driver_threeRound6_visible`, `driver_fourRound6_visible`: 68 each; `nonvacuity_theoremB5_pool_exec`: 114 (0 forbidden) |
| `E2ETheoremB6WitnessV6` | 0 | 4.96 | 7,126,220 | 0 | `8101ad3b7971e21e` | `nonvacuity_theoremB6_pool_exec`: 114 (0 forbidden) |
| `audit/AuditB6Probes` | 0 | 3.74 | 7,089,544 | 0 | `791a3b7ddd5f60e7` | `b6_refutes_s0_v5_no_poolTreeStateInv`: 7; `b6_positive_query_counts_and_real_hkdf`: 59; `b6_refutes_no_committed_deposit`, `b6_refutes_no_committed_withdrawal`: 62 each (0 forbidden) |

---

## 15. Post-AUDIT-B6 pre-genesis non-vacuity witnesses and withdrawal-liveness obstruction (`e2e-witness2`, V7)

Status: **COMPILED — AWAITING INDEPENDENT AUDIT** on branch `e2e-witness2` (branched from `e2e-sound` `5e2a5637853`), targeting the frozen HVZK release pin (`1b85fbcc301`), soundness only (F1 funds + F2 knowledge soundness), native SOL vaults only. Headline theorem statements `theoremA5`, `theoremB6_unified`, and `theoremB6_inMemory` (`E2ETheoremA5.lean`, `E2ETheoremB6.lean`) are **unchanged**. Section 14's V6 witness modules (`E2EPoolExecWitness.lean`, `E2ETheoremA4WitnessV6.lean`, `E2ETheoremB5WitnessV6.lean`, `E2ETheoremB6WitnessV6.lean`, `audit/AuditB6Probes.lean`) are superseded for non-vacuity claims following `docs/end-to-end/AUDIT-B6.md` and `proofs/end-to-end/audit/AuditB6Indep.lean`.

### 15.1 Deployed-pool coverage, relative non-vacuity, and memory-policy log

1. **How a deployed pool is covered (pre-genesis start inside `nPre`)**:
   `AuditB6Indep.poolTreeStateInv_not_preInitClean` proved that any state satisfying `PoolTreeStateInv` (including a live deployed pool state such as `s0_v6`) violates `PreInitClean`, so `SourceStart` cannot start directly at an already-deployed state. The V7 witnesses start from a pre-genesis state `s0_preGenesis ks` (`E2EPreGenesisWitnessV7.lean`) in which every account begins with empty `0`-byte data (`payer` System-owned with `10,000,000` lamports, `vault` Pool-owned with `5,890,880` lamports satisfying `NativeVaultShape`, `dest` System-owned with `1,000,000` lamports, and all other accounts System-owned with `0` lamports and `0` bytes). Pool initialisation (`AS8I`, Round 0) and a deposit (`AS8D`, Round 1) execute inside the `nPre = 2` prior-history prefix of `fullTs H`, followed by the campaign rounds (`nCamp = 2`: withdrawal `ASQ8` in Round 2 and rejected `[0, 0, 0, 0]` in Round 3). This is how a deployed pool is covered by `theoremA5` and `theoremB6_*`: deployment (`AS8I`) and pre-campaign deposits sit inside `nPre`, while `deployState` itself satisfies `PreInitClean` unconditionally.
2. **Meaning of "relative non-vacuity" for cryptographic assumptions**:
   Cryptographic assumptions (`HKDFKeyIndependence`, `Poseidon2` collision resistance `Bounded.CollisionBound`, and `KDFRandomOracle`) are owner-adopted assumptions about the real-world primitives, not finite-toy facts to be witnessed by a low-entropy distribution. In V6, `realWalletPhi6` used a 2-point signature law (1 bit of entropy per user) that failed `HKDFKeyIndependence` on a 1-check distinguisher (`AuditB6Indep.realWalletPhi6_breaks_hkdf_distinguisher`). In V7, `HKDFKeyIndependence` is satisfied using the ideal key law `Phi_real := Phi_ideal := pushLaw (idealKeyProduct witnessBaseLaw6 2) id` at `ε = 0` for every distinguisher `E` (`hkdf_ideal_holds_all_E`), while `Bounded.CollisionBound` and `KDFRandomOracle` remain explicit adopted cryptographic premises. Non-vacuity of `theoremA5` and `theoremB6_inMemory` is therefore **relative non-vacuity**: relative to the adopted runtime/toolchain rows, opaque frozen `AspisX1`/`AspisX2` externals, and the adopted cryptographic assumptions (with `HKDFKeyIndependence` instantiated at `ε = 0` on the ideal law).
3. **Reduction-shape record (`AGENTS.md` resource policy item 5)**:
   During compilation of `E2ETheoremB6WitnessV7.lean`, pass 2 exited with status `134` (`excessive memory consumption detected at 'interpreter'`, peak RSS 7,170,728 KiB, 0 swaps) when `isDefEq` inside `hC` fell back to `TransparencyMode.all` and attempted to unfold `uadvAskN realisticOwnQ7` (`28,424,750` nested `.ask` constructors). Rather than raising the memory cap, the witness was refactored to abstract `(ownQ qa work : Nat)` as free variables in `witnessUadv7Of` and prove `driver_fourRound7Of_visible`, `witnessUadv7Of_ownCampBounded`, and `witnessUadv7Of_within` parametrically before instantiating at `(realisticOwnQ7, realisticB6QA7, realisticB6Work7)`. The refactored module compiled with `exit=0`, `wall=5.44 s`, peak RSS `7,138,704 KiB` (`6.81 GiB`), and `swaps=0`.

### 15.2 Before and after per `AUDIT-B6.md` / `AuditB6Indep.lean` finding

| `AUDIT-B6.md` finding | Before (Section 14, V6) | After (Section 15, V7 `e2e-witness2`) | Classification |
|---|---|---|---|
| **B6-1 (`s0_v6_not_preInitClean`, `nonvacuity_A5_B6_sourceStart_false`)** | `s0_v6` populated eight Pool-owned `ASL8` lanes before `cInit`, so `SourceStart` derived `False` unconditionally on `nonvacuity_theoremA5_pool_exec` and `nonvacuity_theoremB6_pool_exec`. | `s0_preGenesis ks` (`E2EPreGenesisWitnessV7.lean`) has `0`-byte data on every account. `s0_preGenesis_preInitClean` proves `PreInitClean ks.pool masterBytes (s0_preGenesis ks)` unconditionally; `s0_preGenesis_not_poolTreeStateInv` proves `¬ PoolTreeStateInv`; `preGenesisExecRunner_sourceStart` constructs `SourceStart` on `txInit` directly (taking `boxFromVec` and `hInitBody`). Self-probed in `AuditB7SelfProbes.v7_defeats_s0_v6_not_preInitClean` and `v7_defeats_sourceStart_false`. | **Proved** (4 axioms for `PreInitClean`; `SourceStart` constructive modulo `O-ref` fields `boxFromVec`, `hInitBody`). |
| **B6-2 (Free `hInitTrace`/`hDepTrace`/`hWdrTrace`/`hWdrLoad`/`hWdrNull`/`hWdrAcceptH0` and impossible 1-entry logs)** | V6 witnesses assumed free trace, load, nullifier, and acceptance hypotheses; `AuditB6Probes` instantiated `logDep` and `logWdr` with impossible 1-entry `[Entry32.WRITE ...]` lists (`AuditB6Indep.processTraceAt7S_deposit_singleton_false`, `processTraceAt7S_withdrawal_singleton_false`). | All six free hypotheses (`hInitTrace`, `hDepTrace`, `hWdrTrace`, `hWdrLoad`, `hWdrNull`, `hWdrAcceptH0`) are **removed** from `nonvacuity_theoremA5_preGenesis_v7` and `nonvacuity_theoremB6_preGenesis_v7`. Under `preGenesisExecRunner`, adopted `AgaveExecutesPoolEntrypointRow` + `processAt7_success_loggedS` + adopted `rows.metas` **derive**: `logInit` on `cInit`, `logDep` on `cDep` with `2 ≤ logDep.length ∧ ∀ e, logDep ≠ [e]` (`processTraceAt7S_deposit_len_ge`), and whenever `txWdr.1.committed = true`, `logWdr`, `inputsWdr`, `nWdr` with `3 ≤ logWdr.length`, `4 ≤ logWdr.length`, `∀ e, logWdr ≠ [e]`, `verifierRecords logWdr ≠ []`, `load_terminal_inputs_v1 = .ok (.Ok inputsWdr)`, `nullifier = .ok nWdr`, and `nWdr ∈ committedNullifiersForMaster` (`processTraceAt7S_withdrawal_stages`, `preGenesisExecRunner_wdr_derived_of_committed`). Self-probed in `AuditB7SelfProbes.v7_defeats_deposit_singleton_false` and `v7_defeats_withdrawal_singleton_false_and_decoupled_commit`. | **Proved** symbolically from `processTraceAt7S solanaSpec` and adopted `AgaveExecutesPoolEntrypointRow` + `poolAccountMeta` (zero `native_decide`, zero free trace hypotheses). |
| **B6-3 (`poolExecRunner_terminal_commits_even_if_solanaSpec_fails`)** | `stepTx` committed `ASQ8` on `terminalCallSucceeded` even if `processTraceAt7S solanaSpec` failed, leaving `postState = debitFee st payer 5000`. | Under adopted `AgaveExecutesPoolEntrypointRow` (`hPoolExec`, already a premise of `theoremA5` and `theoremB6_*`), `preGenesisExecRunner_wdr_derived_of_committed` proves that whenever `txWdr.1.committed = true`, `processTraceAt7S solanaSpec` succeeds with `logWdr` and `txWdr.1.after = fold32 ... logWdr`. Unassumed `∃ H0, terminalCallSucceeded = true` is formally obstructed without a new adopted row (Section 15.3). | **Proved** conditionally on `txWdr.1.committed = true` under adopted `AgaveExecutesPoolEntrypointRow`; unassumed commitment **obstructed** (Section 15.3). |
| **B6-4 (Degenerate budgets, A5 `Q_P_ext`, query order, and `"AS8M"` magic)** | V6 used `t = 1024`, `Q_hkdf = 8`, `b.work = 1588 < 2 * 1587`, `ownQ = 1` placed after `cWdr`, A5 `Q_P_ext = 34,193` (3-round figure), and master magic `"AS8M"`. | `concreteMaster384_v7` uses `"ASM8"` (`concreteMaster384_v7_magic` proves equality with `POOL_V1_PAIR_FOREST_MASTER_MAGIC.val`). Attacker queries are placed **before** `cWdr` in Round 2 using symbolic `askShaN realisticOwnQ7` / `uadvAskN realisticOwnQ7` (`realisticOwnQ7 = honestCallShaCap = 28,424,750 > 1,585`) and `uadvDeriveN 16`. A5 uses `Q = 28,431,098 = honestCallShaCap + 4 * 1587`, `Q_P_ext = 52,256 = 10,000 + 10,000 + 8,064 * 4`, `k = 4`. B6 uses `b.work = 2^25 = 33,554,432`, `Q = 61,979,182`, `t = 2^30 = 1,073,741,824`, `Q_hkdf = 2^20 = 1,048,576`, `QA = 16`, `Q_P_adv = 10,000`, `Q_P_hon = 10,000 ≥ 57`. Strict lower bounds `¬ OwnCampBounded ... (honestCallShaCap - 1)`, `¬ OwnDriver.Within ... 15`, `¬ OwnDriver.Within ... 0`, and Round-2 frame length `= realisticOwnQ7` are proved symbolically (`witnessUadv7_strict_query_lower_bounds`, `AuditB7SelfProbes.v7_defeats_degenerate_budgets_and_magic`). | **Proved** symbolically (zero kernel evaluation of large numerals). |
| **B6-5 (`realWalletPhi6_breaks_hkdf_distinguisher`)** | V6's `realWalletPhi6` had 1 bit of entropy per user and violated `HKDFKeyIndependence` on `E_hit`. | V7 sets `Phi_real := Phi_ideal` and proves `hkdf_ideal_holds_all_E` (`ε = 0` for every distinguisher `E` at `NU = 2, t = 2^30, Q_hkdf = 2^20`, including `E_hit`, in `AuditB7SelfProbes.v7_defeats_hkdf_break`). | **Proved** under ideal-law relative non-vacuity (Section 15.1 item 2). |
| **B6-6 (Simultaneous sanity / `¬ False` check)** | No single term combined `PreInitClean`, `SourceStart`, derived traces, budgets, and conclusions simultaneously. | `AuditB7SelfProbes.v7_closed_world_sanity_not_false` exhibits an unconditional closed-world term from `(pool, token, system, bytesRow : poolPubkeyBytes)` alone (constructing all 14 distinct keys via `mkPreGenesisKeys7` with `to_bytes ks.master = .ok concreteMasterBytes`, `PreInitClean`, `NativeVaultShape`, `"ASM8"`, budgets, `HKDFKeyIndependence`, and `cRej` rollback). `AuditB7SelfProbes.v7_simultaneous_one_term_A5` and `nonvacuity_theoremB6_preGenesis_v7` exhibit `PreInitClean`, constructive `SourceStart`, derived traces, realistic budgets, `HKDFKeyIndependence`, `Reached.PathLedger`, and full headline conclusions as one simultaneous term. | **Proved** (closed-world term: zero trace/body hypotheses; full A5/B6 terms: relative to adopted headline rows and open items below). |

### 15.3 Formal obstruction to an unassumed committed `ASQ8` withdrawal witness (Rule 6 — NOT adopted)

**Result (proved in `proofs/end-to-end/E2EWitnessV7Obstruction.lean`)**:
Exhibiting a committed `ASQ8` withdrawal (`txWdr.1.committed = true`, equivalently `terminalCallSucceeded pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true`) **without assuming a new liveness/existence row** is formally impossible from the frozen HVZK translations (`AspisX1`, `AspisX2`) and the currently owner-adopted rows alone:

1. **`terminalCallSucceeded_implies_claimsBoxOK`** (zero extra assumptions): every accepting `terminalCallSucceeded` run unconditionally implies `AspisBlitzRustClean.ClaimsBoxOK`, which was explicitly **NOT adopted** on 13 December 2026 and proved formally independent of the frozen translations and adopted `tryReserveExact` (`E2ESameHashAndClaimsBoxObstruction.claimsBoxOK_obstruction_tryReserve`).
2. **`terminalCallSucceeded_implies_sevenAllocsOK`** (under adopted `ContractAny`, `ContractReserve`): every accepting `terminalCallSucceeded` run implies `AspisBlitzRustAlloc.VerifierSevenAllocsOK` (unadopted allocation-success obligations beyond preservation-only `tryReserveExact`).
3. **`terminalCallSucceeded_implies_programIds_bound`**: every accepting `terminalCallSucceeded` run implies `∃ p reg, AspisX1.r1_pool_adapter.pool_program_id = .ok p ∧ AspisX1.r1_pool_adapter.registry_program_id = .ok reg` (opaque frozen `AspisX1` axioms).
4. **`processTraceAt7S_withdrawal_implies_write_ok` and `write_boundary_allows_always_err`**: every successful `ASQ8` execution of `processTraceAt7S` requires `∃ acc lo hi bs, AspisX2.account_write.write_account_data_v1 acc lo hi bs = .ok (.Ok ())`, whereas the adopted write-boundary rows (`poolWriteData` and `poolFrame12`) are implication-only and are satisfied by the total, non-failing interpretation `writeFn := fun _ _ _ _ => .ok (.Err .InvalidAccountData)` under which no write succeeds.
5. **`processTraceAt7S_implies_setReturnData_and_txLevel`**: every successful `processTraceAt7S` execution unconditionally requires opaque `AspisX2` axioms `solana_program.program.set_return_data empty = .ok ()` and `∃ h, env.stackHeight = .ok h ∧ solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok h`.
6. **`stepTx_terminal_committed_iff`**: on any `ASQ8` call targeting `pool`, `(stepTx ...).1.1.committed = true ↔ terminalCallSucceeded pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true`. Consequently:
   - Adopted `AgaveExecutesPoolEntrypointRow` has `ok = true` as its **antecedent**, so it cannot derive `committed = true` for `ASQ8` without circularity.
   - Adopted `CpiReturnDataAttributionRow` relates `solanaSpec` (`sdkDigest`, `AspisX2.solana_hash.Hash.to_bytes`) to `AspisX1` physical `hashv`; bridging `terminalWithDigest sdkDigest` to `terminalWithDigest (sharedDigest H0)` (`AspisX1.solana_hash.Hash.to_bytes`) requires `SameHashBytes`, which was explicitly **NOT adopted** on 13 December 2026 (`sameHashBytes_obstruction_nonfailing`).

**Exact candidate row text that would be needed to witness a non-conditional committed `ASQ8` withdrawal (NOT adopted — stopped on this item)**:

```lean
/-- CANDIDATE LIVENESS ROW — NOT ADOPTED (recorded per Rule 6 only).
    States that at least one valid pre-genesis-reachable `ASQ8` withdrawal call `cWdr`
    for `(pool, master)` is accepted by the translated verifier under some SHA-256 oracle `H0`,
    and is simultaneously accepted by `processTraceAt7S solanaSpec`. -/
def ValidWithdrawalLivenessRow
    (dc : DataCells) (lc : LamportCells)
    (pool master : solana_pubkey.Pubkey)
    (envOf : Slice U8 → InvocationSyscalls7) : Prop :=
  ∃ (cWdr : TerminalCall Unit) (mAcc : solana_account_info.AccountInfo)
    (H0 : Bytes → State) (logWdr : List (Entry32 processor.SolanaPoolCpiRuntimeV1)),
    cWdr.pool = pool ∧
    hasTerminalMagic cWdr.data ∧
    Slice.index_usize cWdr.accounts 0#usize = .ok mAcc ∧
    mAcc.key = master ∧
    terminalCallSucceeded pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true ∧
    processTraceAt7S solanaSpec (envOf cWdr.data) pool cWdr.accounts cWdr.data [] =
      .ok (.Ok (), logWdr)
```

*(A finer-grained alternative would decompose `ValidWithdrawalLivenessRow` into: (i) proving `ClaimsBoxOK`, `VerifierSevenAllocsOK`, and `SameHashBytes` after re-translating `AspisX1`/`AspisX2` externals on a non-frozen pin, plus (ii) adopting liveness/completeness rows for `write_account_data_v1`, `set_return_data`, `TRANSACTION_LEVEL_STACK_HEIGHT`, `pool_program_id`/`registry_program_id`, and `solana_sha256_hasher.hashv` returning `.ok` on valid inputs.)*

- **Pros of adopting `ValidWithdrawalLivenessRow` (or its decomposition)**:
  - Would remove the conditional guard `txWdr.1.committed = true → ...` on the withdrawal branch of the V7 non-vacuity witnesses, yielding an unconditional `∃ H0, nWdr ∈ committedNullifiersForMaster ... (fullTs H0)` term inside Lean.
  - Because `ValidWithdrawalLivenessRow` is purely an existence (completeness/liveness) witness for one valid withdrawal and is **not** a premise of `theoremA5` or `theoremB6_*`, it would not weaken the soundness theorems themselves.
- **Cons of adopting `ValidWithdrawalLivenessRow` (reasons NOT to adopt it here)**:
  - `terminalCallSucceeded = true` strictly entails `ClaimsBoxOK` and `VerifierSevenAllocsOK` (`E2EWitnessV7Obstruction.lean`), so adopting `ValidWithdrawalLivenessRow` would **implicitly adopt `ClaimsBoxOK`**, contradicting the binding 13 December 2026 owner decision that `ClaimsBoxOK` and `SameHashBytes` are NOT adopted.
  - A monolithic existential row masks multiple distinct opaque Aeneas external gaps (`ClaimsBoxOK`, `VerifierSevenAllocsOK`, `SameHashBytes`, `write_account_data_v1`, `set_return_data`, `TRANSACTION_LEVEL_STACK_HEIGHT`, `pool_program_id`, `registry_program_id`) behind one assumption, conflicting with the 10 December 2026 policy against adopting assumptions to paper over refinement gaps.
  - Soundness theorems (`theoremA5`, `theoremB6_unified`, `theoremB6_inMemory`) are already witnessed non-vacuously without it: `cInit` (`AS8I`) and `cDep` (`AS8D`) commit unconditionally under `preGenesisExecRunner` with traces derived from adopted `AgaveExecutesPoolEntrypointRow`, `cRej` rolls back unconditionally, and `cWdr` derives every trace/CPI/load/nullifier/state-update fact conditionally on `txWdr.1.committed = true`.

Per Rule 6, this row is **NOT adopted** and work stops on unconditional `ASQ8` commitment.

### 15.4 Honest list of remaining open items on the V7 witnesses

- **Unconditional `ASQ8` withdrawal liveness**: formally obstructed without adopting a new liveness row or re-translating opaque frozen externals (Section 15.3).
- **`SourceStart` `O-ref` fields (`boxFromVec`, `hInitBody`)**: `hClean` (`PreInitClean`), `hMasterBytes`, `hInitCommitted`, `hInitInsts`, `hInitEq`, `hInitProg`, `hInitMagic`, and `hInitMasterKey` are all proved/constructed on `s0_preGenesis`; `boxFromVec : BoxArrayFromVec8 Lane12` and `hInitBody : indexedBodyRows` remain explicit parameters of `preGenesisExecRunner_sourceStart`, `nonvacuity_theoremA5_preGenesis_v7`, and `nonvacuity_theoremB6_preGenesis_v7`.
- **`hWdrDepth` in `nonvacuity_theoremB6_preGenesis_v7`**: `TerminalCall.canonicalProgram` wraps `Classical.choose` on `Realizes terminal 1587` (`E2EPortHNightCanonicalCall.lean`), hiding syntactic tree-depth `ProgReadsBounded 1587` when `cWdr` loads. `nonvacuity_theoremA5_preGenesis_v7` does not need `hWdrDepth` (discharged via `shared_sha_budget_of_decomposed`); `nonvacuity_theoremB6_preGenesis_v7` retains `hWdrDepth` solely for `OwnInClass`.
- **Witness-level simplifications carried over from V5/V6**: `witnessPlanOf6` uses `Classical.choose` to invert `R0P.ownerKey`, `ownDrv` returns `.done none`, `witnessUadv7` ignores the honest wallet call's reply bytes, and external uncounted resource inputs (`Q_P_adv`, `Q_P_hon`, `t`, `Q_hkdf`) remain explicit parameters of `theoremB6_*`.
- **Unchanged headline-theorem open items**: `SameHashBytes` and `ClaimsBoxOK` (not adopted), whole-log `honestBook` exclusion (`AuditB5Indep.laterCheck_b5`), chain-adaptive schedules (`M-F2-2`), multi-instruction transactions, SPL vaults, SBF compiler refinement, and syntactic metering of pure-continuation Poseidon2/HKDF work (`O-prob`).

### 15.5 Single-file compilation and `#print axioms` audit receipts (`e2e-witness2`, V7)

Every module below compiled individually in dependency order on a dedicated Linux x86_64 build host with Lean 4.36.0-rc2 (`-j3`, `-M7000`, inside a cgroup scope with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, at most two Lean processes) against the single pinned `1b85fbcc301` HVZK object set plus the `e2e-witness` `.olean` cache. Every target exited with code 0, zero swaps, zero warnings, and zero forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`).

| Target module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (prefix) | Headline `#print axioms` |
|---|---:|---:|---:|---:|---|---|
| `E2EWitnessV7Obstruction` | 0 | 3.87 | 7,094,088 | 0 | `ca1f4541d700b11a` | `unadopted_obstructions_summary`: 4; `write_boundary_allows_always_err`: 6; `processTraceAt7S_withdrawal_implies_write_ok`, `processTraceAt7S_implies_setReturnData_and_txLevel`: 61 each; `terminalCallSucceeded_extracts_stages`, `terminalCallSucceeded_implies_claimsBoxOK`, `terminalCallSucceeded_implies_sevenAllocsOK`, `terminalCallSucceeded_implies_programIds_bound`, `stepTx_terminal_committed_iff`: 66 each (0 forbidden) |
| `E2EPreGenesisWitnessV7` | 0 | 4.60 | 7,170,812 | 0 | `50cd6751ac83b81d` | `eval_askShaN_len`: 1; `concreteMaster384_v7_magic`, `realisticBudgets7_valid`: 3 each; `s0_preGenesis_preInitClean`: 4; `mkPreGenesisKeys7_masterBytes`: 6; `s0_preGenesis_not_poolTreeStateInv`: 7; `processTraceAt7S_deposit_len_ge`, `processTraceAt7S_withdrawal_stages`, `preGenesisExecRunner_runtimeFaithful`, `preGenesisExecRunner_init_derived`, `preGenesisExecRunner_dep_derived`, `preGenesisExecRunner_wdr_derived_of_committed`: 62 each; `preGenesisExecRunner_sourceStart`: 80 (0 forbidden) |
| `E2ETheoremA5WitnessV7` | 0 | 3.97 | 7,097,292 | 0 | `1538f3a90129c888` | `fourRoundSelect7_frames`, `fourRoundSelect7_budgets`: 59 each; `nonvacuity_theoremA5_preGenesis_v7`: 89 (0 forbidden) |
| `E2ETheoremB6WitnessV7` | 0 | 5.44 | 7,138,704 | 0 | `5ef103fd84f8fbfd` | `hkdf_ideal_holds_all_E`: 3; `witnessUadv7_strict_query_lower_bounds`: 59; `driver_fourRound7_visible`: 68; `nonvacuity_theoremB6_preGenesis_v7`: 114 (0 forbidden) |
| `audit/AuditB7SelfProbes` | 0 | 4.41 | 7,091,556 | 0 | `a209ceeb3c05f778` | `v7_defeats_hkdf_break`: 3; `v7_defeats_s0_v6_not_preInitClean`: 7; `v7_defeats_degenerate_budgets_and_magic`: 59; `v7_defeats_deposit_singleton_false`, `v7_defeats_withdrawal_singleton_false_and_decoupled_commit`: 62 each; `v7_withdrawal_obstruction_recheck`: 66; `v7_defeats_sourceStart_false`, `v7_closed_world_sanity_not_false`: 80 each; `v7_simultaneous_one_term_A5`: 89 (0 forbidden) |


---

## 16. V8 Payout-Exercising Witnesses, Completeness Rows, and Remaining External Obstructions (`e2e-witness3`)

Status: **COMPILED — PENDING INDEPENDENT AUDIT**. All eight new or updated modules on branch `e2e-witness3` (branched from `e2e-sound` `1de06ab93b6`) compiled individually on the dedicated Linux build host (`-j3`, `-M7000`, inside a cgroup scope with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, at most two Lean processes) against the single pinned HVZK release object set (`1b85fbcc301`) plus the prior witness `.olean` cache. Every target exited with code 0, zero swaps, zero warnings, and zero forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`).

### 16.1 Scope, V7 fixes, and before/after comparison against `AUDIT-B7.md`

Per the binding owner decision of 16 December 2026, a decomposed set of eleven **witness-only completeness rows** (`proofs/end-to-end/E2ECompletenessRows.lean`) is adopted exclusively for non-vacuity witnesses and is never used as a premise of `theoremA5`, `theoremB6_unified`, `theoremB6_inMemory`, or any soundness lemma. `SameHashBytes` is **not** adopted.

| `AUDIT-B7.md` / job item | Before (Section 15, V7 `e2e-witness2`) | After (Section 16, V8 `e2e-witness3`) | Status |
|---|---|---|---|
| **Runner defect on `AS8I`/`AS8D` (`preGenesisExecRunner_empty_deposit_commits_while_solanaSpec_fails`, `preGenesisExecRunner_nonTerminal_commits_even_if_solanaSpec_fails`)** | `preGenesisExecRunner.nonTerminalCommitted` checked only `c.pool = pool && isInitOrDepositMagic c.data`, committing even an empty-accounts 4-byte `"AS8D"` call where `processTraceAt7S solanaSpec` fails. | `payoutExecRunner.nonTerminalCommitted` (`E2EPayoutWitnessV8.lean`) commits a non-terminal Pool call if and only if `∃ log, processTraceAt7S solanaSpec (envOf c.data) pool c.accounts c.data [] = .ok (.Ok (), log)`. Defeats both probes (`payoutExecRunner_nonTerminal_fails_if_solanaSpec_fails`, `AuditB8SelfProbes.v8_defeats_empty_deposit_and_nonTerminal_probes`) and proves `AgaveExecutesPoolEntrypointRow` on non-terminal Pool calls by construction (`payoutExecRunner_agaveExec_nonTerminal`). | **Proved** (pending audit) |
| **Runner defect on `.direct` (`poolExecRunner_direct_always_fails`, `preGenesisExecRunner_direct_always_fails`)** | `nonTerminalCommitted` returned `false` for every `.direct` call. | `payoutExecRunner.nonTerminalCommitted` returns `decide (ix.program_id ≠ pool)` on `.direct ix infos`. Every non-Pool `.direct` call commits (`payoutExecRunner_direct_nonPool_commits`, `AuditB8SelfProbes.v8_defeats_direct_always_fails`). | **Proved** (pending audit) |
| **Runner `postState` fallback on `ASQ8` (`poolExecRunner_terminal_commits_even_if_solanaSpec_fails`)** | When `processTraceAt7S solanaSpec` failed while `terminalCallSucceeded = true`, `postState` silently returned `debitFee st payer 5000` with unchanged account data. | `payoutExecRunner.postState` folds `processTraceAt7S solanaSpec`'s log when present and otherwise folds the oracle trace `out` from `answer ans = some ((.Ok (), (), ()), out)` via `fold32` (`payoutExecRunner_terminal_folds_oracle_log_if_solanaSpec_fails`). Defeats the `res.2 = debitFee ∧ ∀ k, copied_data unchanged` conclusion (`AuditB8SelfProbes.v8_defeats_terminal_postState_collapses_to_debitFee`). Note that `res.1.1.committed = true` on `ASQ8` when `terminalCallSucceeded = true` is a property of `stepTx` (`E2EHarvestCampaignTrace.lean:157`), outside `CampaignValidatorRunner`. | **Proved** on `postState`; `stepTx` commitment rule unchanged (pending audit) |
| **Pre-genesis 5-round campaign with unconditional native-SOL payout, double-spend, and unearned attempt** | V7 had 4 rounds (`cInit`, `cDep`, `cWdr`, `cRej`), with `cWdr` guarded by `txWdr.1.committed = true → ...`; `shortAsq8` with 1 account satisfied all V7 `cWdr` hypotheses, leaving zero payouts and empty nullifiers (`AuditB7Indep.v7_uncommitted_wdr_zero_payouts_zero_nullifiers`). | V8 (`E2ETheoremA5WitnessV8.lean`, `E2ETheoremB6WitnessV8.lean`) runs 5 rounds (`nPre = 2`, `nCamp = 3`) from `s0_preGenesis_v8 ks`: `cInit` (`AS8I`, commits), `cDep` (`AS8D`, commits, `2 ≤ logDep.length`), `cWdr` (`ASQ8` native-SOL withdrawal, **commits unconditionally**, strictly debits `ks.vault` by `wplan.amount.val > 0` via `faithful33_withdraw_syncS` + `plan_native_withdrawal_spec`, emits `nWdr ∈ committedNullifiersForMaster`), `cDbl` (`ASQ8` double-spend loading the same `nWdr` on `ks.master`, whose rejection `txDbl.1.committed = false` is **derived** from the headline `.Nodup` conclusion with zero `hDblFail` hypothesis), and concrete 1-account `cUnearned8` (`ASQ8` unearned attempt, rejected unconditionally). `shortAsq8` cannot satisfy `hWdrCommit` (`AuditB8SelfProbes.v8_defeats_shortAsq8_as_cWdr`). | **Proved** relative to `hInitExec`, `hDepExec`, `hWdrCommit` (remaining external blockers proved in §16.4; pending audit) |
| **`SourceStart.boxFromVec`, `ClaimsBoxOK`, `VerifierSevenAllocsOK`, `Binds`** | `boxFromVec : BoxArrayFromVec8 Lane12` was a free parameter in V7; `ClaimsBoxOK`, `VerifierSevenAllocsOK`, and `Binds` were blocked by unadopted externals. | Discharged in V8 from witness-only `CompletenessRows20261216` (`E2ECompletenessRows.lean`). `boxFromVec` is removed as a parameter of `payoutExecRunner_sourceStart_of_completeness`, `nonvacuity_theoremA5_payout_v8`, and `nonvacuity_theoremB6_payout_v8`. | **Proved** from 16 Dec completeness rows (pending audit) |
| **V7 `nonvacuity_theoremB6_preGenesis_v7` stated conclusion & `AuditB7SelfProbes.lean:42` citation** | `nonvacuity_theoremB6_preGenesis_v7` omitted vault solvency and both B6 probability bounds from its return type; `AuditB7SelfProbes.lean:42` cited a nonexistent `v7_simultaneous_one_term_B6`. | `E2ETheoremB6WitnessV7.lean` now states and proves vault solvency (`NativeVaultShape ∧ rentMin ≤ copied_lamports`), `badMass5 ≤ b5ExactBound ...`, and `badMass5 ≤ b5D4Bound ...` in `nonvacuity_theoremB6_preGenesis_v7`. `AuditB7SelfProbes.lean:42` now cites `E2ETheoremB6WitnessV7.nonvacuity_theoremB6_preGenesis_v7`. Both recompiled cleanly (§16.6). | **Fixed & recompiled** |
| **Payer balance and KDF point distinctness (B7-5)** | `s0_preGenesis` gave `payer` `10,000,000` lamports (below mainnet rent `111,805,440`); `uadvDeriveN` repeated `attKdfPoint6` 16 times. | `s0_preGenesis_v8` funds `payer` at `1,000,000,000` lamports (`≥ 111,805,440 + 5 * 5,000`, `s0_preGenesis_v8_payer_covers_rent`); `uadvDeriveN8` issues 16 pairwise-distinct KDF points `attKdfPoint8 15 .. attKdfPoint8 0` (`attKdfPoint8_injective_lt`). | **Proved** (pending audit) |

### 16.2 Complete inventory and exact text of the 11 witness-only completeness rows (`E2ECompletenessRows.lean`)

Every row below is defined as a named `Prop` (never a Lean `axiom`) in `proofs/end-to-end/E2ECompletenessRows.lean`, carries a docstring citing its Rust std / Agave / crate source and marking it as a **COMPLETENESS row** (adopted 16 December 2026, witness-only), and is proved jointly satisfiable (`completeness_rows_jointly_satisfiable`). `SameHashBytes` is **not** adopted.

1. **`X1VecTryReserveExactCompleteness`** (`AspisX1.alloc.vec.Vec.try_reserve_exact`, `AspisX1/FunsExternal.lean:91`; Rust std `library/alloc/src/vec/mod.rs:1578`):
```lean
def X1VecTryReserveExactCompleteness : Prop :=
  (∃ out, AspisX1.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new U8) 14759#usize = .ok (.Ok (), out)) ∧
  (∃ out, AspisX1.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (Array AspisX1.aspis_core.field.QM31 29#usize)) 3#usize = .ok (.Ok (), out)) ∧
  (∃ out, AspisX1.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (Array AspisX1.aspis_core.field.QM31 6#usize)) 22#usize = .ok (.Ok (), out)) ∧
  (∃ out, AspisX1.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (Array AspisX1.aspis_core.field.QM31 4#usize)) 22#usize = .ok (.Ok (), out)) ∧
  (∃ out, AspisX1.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new AspisX1.aspis_core.field.QM31) 22#usize = .ok (.Ok (), out)) ∧
  (∃ out, AspisX1.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new U64) 416#usize = .ok (.Ok (), out)) ∧
  (∃ out, AspisX1.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (Array AspisX1.aspis_core.field.QM31 4#usize)) 26#usize = .ok (.Ok (), out))
```

2. **`X1VecIntoBoxedSliceCompleteness`** (`AspisX1.alloc.vec.Vec.into_boxed_slice`, `AspisX1/FunsExternal.lean:101`; Rust std `library/alloc/src/vec/mod.rs:1731`):
```lean
def X1VecIntoBoxedSliceCompleteness : Prop :=
  ∀ (v : alloc.vec.Vec (Array AspisX1.aspis_core.field.QM31 29#usize)),
    v.val.length = 3 →
    ∃ box : Slice (Array AspisX1.aspis_core.field.QM31 29#usize),
      AspisX1.alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v = .ok box ∧
      box.val.length = 3
```

3. **`X1BoxArrayTryFromCompleteness`** (`AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from`, `AspisX1/FunsExternal.lean:82`; Rust std `library/alloc/src/boxed/convert.rs:272`):
```lean
def X1BoxArrayTryFromCompleteness : Prop :=
  ∀ (box : Slice (Array AspisX1.aspis_core.field.QM31 29#usize)),
    box.val.length = 3 →
    ∃ seed : Array (Array AspisX1.aspis_core.field.QM31 29#usize) 3#usize,
      AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 3#usize box =
        .ok (.Ok seed)
```

4. **`X2VecIntoBoxedSliceCompleteness`** (`AspisX2.alloc.vec.Vec.into_boxed_slice`, `AspisX2/FunsExternal.lean:228`; Rust std `library/alloc/src/vec/mod.rs:1731`):
```lean
def X2VecIntoBoxedSliceCompleteness : Prop :=
  ∀ (v : alloc.vec.Vec Lane12),
    ∃ s : Slice Lane12,
      AspisX2.alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v = .ok s ∧
      s.val = v.val
```

5. **`X2BoxArrayTryFromCompleteness`** (`AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from`, `AspisX2/FunsExternal.lean:219`; Rust std `library/alloc/src/boxed/convert.rs:272`):
```lean
def X2BoxArrayTryFromCompleteness : Prop :=
  (∀ (s : Slice Lane12), s.val.length = 8 →
    ∃ arr : Array Lane12 8#usize,
      AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 8#usize s = .ok (.Ok arr)) ∧
  (∀ (s : Slice Lane12) (arr : Array Lane12 8#usize),
    AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 8#usize s = .ok (.Ok arr) →
    arr.val = s.val)
```

6. **`X2WriteAccountDataCompleteness`** (`AspisX2.account_write.write_account_data_v1`, `AspisX2/FunsExternal.lean:544`; `programs/aspis-pool/src/account_write.rs:21-28`, `solana-account-info 2.3.0`, Agave `program-runtime/src/serialization.rs`):
```lean
def X2WriteAccountDataCompleteness (cellBytes : AspisX2.PoolCellBytes) : Prop :=
  ∀ (acc : AspisX2.solana_account_info.AccountInfo) (lo hi : Usize) (bs : Slice U8),
    acc.is_writable = true →
    lo.val ≤ hi.val →
    hi.val - lo.val = bs.val.length →
    hi.val ≤ (cellBytes acc.data).val.length →
    AspisX2.account_write.write_account_data_v1 acc lo hi bs = .ok (.Ok ())
```

7. **`X2SetReturnDataCompleteness`** (`AspisX2.solana_program.program.set_return_data`, `AspisX2/FunsExternal.lean:345`; `solana-program 2.3.0/src/program.rs:106`, Agave `SyscallSetReturnData`, `MAX_RETURN_DATA = 1024`):
```lean
def X2SetReturnDataCompleteness : Prop :=
  ∀ (s : Slice U8), s.val.length ≤ 1024 →
    AspisX2.solana_program.program.set_return_data s = .ok ()
```

8. **`SharedSha256HashvCompleteness`** (`solana_sha256_hasher.hashv`, `AspisShared/FunsExternal.lean:53`; `solana-sha256-hasher 2.3.0/src/lib.rs:32`, Agave `SyscallHash`):
```lean
def SharedSha256HashvCompleteness : Prop :=
  ∀ (parts : Slice (Slice U8)),
    ∃ h : solana_hash.Hash, solana_sha256_hasher.hashv parts = .ok h
```

9. **`X2TxLevelStackHeightCompleteness`** (`AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT`, `AspisX2/FunsExternal.lean:317`; `solana-instruction 2.3.3/src/lib.rs:290`):
```lean
def X2TxLevelStackHeightCompleteness : Prop :=
  AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok 1#usize
```

10. **`X1PoolProgramIdCompleteness`** (`AspisX1.r1_pool_adapter.pool_program_id`, `AspisX1/FunsExternal.lean:216`; `programs/r1-cost-probe/src/r1_pool_adapter.rs:89-91`):
```lean
def X1PoolProgramIdCompleteness : Prop :=
  ∃ p : Array U8 32#usize, AspisX1.r1_pool_adapter.pool_program_id = .ok p
```

11. **`X1RegistryProgramIdCompleteness`** (`AspisX1.r1_pool_adapter.registry_program_id`, `AspisX1/FunsExternal.lean:212`; `programs/r1-cost-probe/src/r1_pool_adapter.rs:94-96`):
```lean
def X1RegistryProgramIdCompleteness : Prop :=
  ∃ reg : Array U8 32#usize, AspisX1.r1_pool_adapter.registry_program_id = .ok reg
```

### 16.3 No-use-in-soundness verification

Two independent checks confirm that none of the eleven completeness rows (nor `E2ECompletenessRows`) appear in any soundness theorem or lemma:

1. **Repository grep across `proofs/end-to-end/`, `proofs/soundness/`, and `proofs/sequence-invariants/`**:
   Searching for `E2ECompletenessRows`, `CompletenessRows`, and all eleven row names returns **only** the six V8 witness/obstruction/self-probe files:
   - `proofs/end-to-end/E2ECompletenessRows.lean`
   - `proofs/end-to-end/E2EWitnessV8Obstruction.lean`
   - `proofs/end-to-end/E2EPayoutWitnessV8.lean`
   - `proofs/end-to-end/E2ETheoremA5WitnessV8.lean`
   - `proofs/end-to-end/E2ETheoremB6WitnessV8.lean`
   - `proofs/end-to-end/audit/AuditB8SelfProbes.lean`
   Zero occurrences in `E2ETheoremA5.lean`, `E2ETheoremB6.lean`, or any soundness dependency.
2. **`#print axioms` on headline theorems (`audit/AuditB8SelfProbes.lean`)**:
   `#print axioms AspisE2E.TheoremA.theoremA5`, `#print axioms AspisE2E.TheoremB6.theoremB6_unified`, and `#print axioms AspisE2E.TheoremB6.theoremB6_inMemory` all report identical axiom sets to Sections 12–13, with zero matches for `Completeness`, `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`.

### 16.4 Remaining external blockers to unassumed traces (Rule 6 — `E2EWitnessV8Obstruction.lean`)

Even with all eleven completeness rows of `E2ECompletenessRows.lean` plus all previously owner-adopted rows, deriving unassumed `AS8I` (`hInitExec`), `AS8D` (`hDepExec`), or native-SOL vault-debiting `ASQ8` (`hWdrCommit`) executions in Lean remains formally obstructed by additional opaque frozen `AspisX2` externals outside the 16 December 2026 list. Per Rule 6, no unauthorized rows were adopted for these externals; instead each blocker is proved formally in `proofs/end-to-end/E2EWitnessV8Obstruction.lean` and the witness stops at explicit `hInitExec`, `hDepExec`, `hWdrCommit` hypotheses:

1. **`AspisX2.account_write.transfer_lamports_v1`** (`AspisX2/FunsExternal.lean:551`):
   - `settleTrace32_native_implies_transfer_lamports_ok` proves every successful native-SOL withdrawal settlement requires `∃ va da amt, transfer_lamports_v1 va da amt = .ok (.Ok ())`.
   - `transfer_lamports_boundary_allows_always_err` proves the adopted boundary `transferLamportsPoolFnV2` is implication-only and is satisfied by the total always-error interpretation `fun _ _ _ => .ok (.Err .InvalidAccountData)` under which no native lamport transfer succeeds.
2. **`AspisX2.solana_account_info.AccountInfo.try_borrow_data`** (`AspisX2/FunsExternal.lean:275`):
   - `decode_master_account_implies_x2_borrow_ok`, `load_terminal_inputs_implies_x2_borrow_ok`, and `terminalCallSucceeded_implies_x2_borrow_ok` prove every `AS8D` deposit and every `ASQ8` withdrawal requires `∃ acc guard rel s, AccountInfo.try_borrow_data acc = .ok (.Ok guard, rel) ∧ deref guard = .ok s`.
   - `poolBorrowCarried_allows_always_err` proves adopted `PoolBorrowCarried` is implication-only and is satisfied by `fun _ => .ok (.Err .AccountBorrowFailed, fun _ => ())` under which no borrow succeeds.
3. **`AspisX2.solana_sdk_ids.native_loader.id`** (`AspisX2/FunsExternal.lean:435`):
   - `require_payer_and_system_program_implies_native_loader_ok` and `nativeInitializeTrace_implies_native_loader_ok` prove every `AS8I` native pool initialisation requires `∃ nl, native_loader.id = .ok nl`, which is an opaque frozen `AspisX2` constant with no adopted row.
4. **Marker-derivation externals (`AspisX2.solana_hash.Hash.to_bytes`, `AspisX2.core.str.converts.from_utf8`, `AspisX2.solana_pubkey.Pubkey.create_with_seed`)** (`AspisX2/FunsExternal.lean:287, 210, 367`):
   - `marker_address_implies_from_utf8_and_create_with_seed_and_x2_hash` proves `derive_pair_forest_marker_address_v1` requires all three opaque externals to return `.ok`, none of which has an adopted completeness row (and `SameHashBytes` is explicitly not adopted).

### 16.5 Rerun of every `AuditB6Indep` and `AuditB7Indep` probe against V8 (`audit/AuditB8SelfProbes.lean`)

| Original probe | Result against V8 | V8 evidence / explanation |
|---|---|---|
| `AuditB6Indep.s0_v6_not_preInitClean` | **FAILS** | `v8_defeats_preInitClean_and_rent_probes`: `PreInitClean ks.pool masterBytes (s0_preGenesis_v8 ks)`. |
| `AuditB6Indep.poolTreeStateInv_not_preInitClean` | **FAILS** (on V8 initial state) | `s0_preGenesis_v8_not_poolTreeStateInv`: `s0_preGenesis_v8` is pre-genesis (`¬ PoolTreeStateInv`). |
| `AuditB6Indep.nonvacuity_A5_B6_sourceStart_false` | **FAILS** | `payoutExecRunner_sourceStart_of_completeness` builds `SourceStart` directly from `s0_preGenesis_v8` and `CompletenessRows20261216`. |
| `AuditB6Indep.processTraceAt7S_deposit_singleton_false` | **FAILS** | `payoutExecRunner_dep_commits`: `2 ≤ logDep.length ∧ ∀ e, logDep ≠ [e]`. |
| `AuditB6Indep.processTraceAt7S_withdrawal_singleton_false` | **FAILS** | `payoutExecRunner_wdr_commits_and_debits_vault`: `4 ≤ logWdr.length ∧ ∀ e, logWdr ≠ [e] ∧ verifierRecords logWdr ≠ []`. |
| `AuditB6Indep.poolExecRunner_terminal_commits_even_if_solanaSpec_fails` / `AuditB7Indep.preGenesisExecRunner_terminal_commits_even_if_solanaSpec_fails` | **FAILS on `res.2 = debitFee` and unchanged data** (`committed = true` alone is `stepTx`) | `v8_defeats_terminal_postState_collapses_to_debitFee` exhibits an oracle trace `out` where `payoutExecRunner` folds `out` via `fold32`, proving `(res.2 acc.key).copied_data ≠ (st acc.key).copied_data ∧ res.2 ≠ debitFee st payer 5000`. |
| `AuditB6Indep.poolExecRunner_direct_always_fails` / `AuditB7Indep.preGenesisExecRunner_direct_always_fails` | **FAILS** | `v8_defeats_direct_always_fails`: `.direct ix infos` with `ix.program_id ≠ pool` commits (`committed = true`). |
| `AuditB6Indep.witness_budgets_and_magic_check` | **FAILS** | `"ASM8"` magic, `ownQ = 28,424,750`, `b.work = 2^25`, `Q_P_hon = 10,000 ≥ 57`, `Q_P_ext = 60,320`, `QA = 16`, strict lower bounds (`witnessUadv8_strict_query_lower_bounds`, `realisticBudgets8_valid`). |
| `AuditB6Indep.constant_four_point_law_ne_ideal` / `realWalletPhi6_breaks_hkdf_distinguisher` | **FAILS** | `v8_budgets_distinct_kdf_and_hkdf`: `Phi_real := Phi_ideal` satisfies `HKDFKeyIndependence` at `ε = 0` on `E_hit`. |
| `AuditB7Indep.preGenesisExecRunner_nonTerminal_commits_even_if_solanaSpec_fails` | **FAILS** | `payoutExecRunner_nonTerminal_fails_if_solanaSpec_fails`: non-terminal Pool calls roll back (`committed = false`) whenever `processTraceAt7S solanaSpec` fails. |
| `AuditB7Indep.preGenesisExecRunner_empty_deposit_commits_while_solanaSpec_fails` | **FAILS** | `v8_defeats_empty_deposit_and_nonTerminal_probes`: on empty-accounts 4-byte `"AS8D"`, `processTraceAt7S solanaSpec` fails AND `payoutExecRunner` returns `committed = false`. |
| `AuditB7Indep.boxArrayFromVec8_opaque_independent` | **DISCHARGED in V8** | `boxArrayFromVec8_lane12_of_completeness` derives `BoxArrayFromVec8 Lane12` from Rows 4–5 of `CompletenessRows20261216`; V8 takes no free `boxFromVec`. |
| `AuditB7Indep.shortAsq8_satisfies_hWdrDepth` | **FAILS as a `cWdr` witness** (`realizes_not_implies_progReadsBounded` still explains why `hWdrDepth`/`hDblDepth` remain in B6) | `v8_defeats_shortAsq8_as_cWdr` proves 1-account `cUnearned8` cannot satisfy V8's `hWdrCommit`. |
| `AuditB7Indep.v7_uncommitted_wdr_zero_payouts_zero_nullifiers` | **FAILS** | Both `nonvacuity_theoremA5_payout_v8` and `nonvacuity_theoremB6_payout_v8` prove `txWdr.1.committed = true`, `nWdr ∈ committedNullifiersForMaster` (nonempty), and strict vault debit `(txWdr.1.after ks.vault).copied_lamports.val < (txDep.1.after ks.vault).copied_lamports.val`. |
| `AuditB7Indep.not_claimsBoxOK_forces_v7_zero_payouts` | **FAILS** | `v8_defeats_not_claimsBoxOK_trigger`: `CompletenessRows20261216` derives `ClaimsBoxOK`, refuting `¬ ClaimsBoxOK`. |
| `AuditB7Indep.indep_terminalCallSucceeded_entails_unadopted` / `processTraceAt7S_deposit_implies_write_ok` | **RESOLVED for the 11 adopted completeness rows; EXTENDED to remaining externals** | Rows 1–11 discharge `ClaimsBoxOK`, `VerifierSevenAllocsOK`, `Binds`, `write_account_data_v1`, `set_return_data`, `hashv`, `TRANSACTION_LEVEL_STACK_HEIGHT`; remaining un-adopted externals are proved in `E2EWitnessV8Obstruction.lean` (§16.4). |
| `AuditB7Indep.v7_budgets_attQuery7_and_rent_check` (payer rent & repeated KDF point) | **FAILS** | `s0_preGenesis_v8_payer_covers_rent` (`1,000,000,000 ≥ 111,805,440 + 25,000`) and `v8_budgets_distinct_kdf_and_hkdf` (16 pairwise-distinct `attKdfPoint8 j`). |
| `AuditB7Indep.v7_phi_ideal_full_support_and_zero_eps` | **STILL HOLDS (permitted)** | `Phi_real := Phi_ideal` at `ε = 0` is retained as permitted by the job specification. |

### 16.6 Single-file compilation and `#print axioms` audit receipts (`e2e-witness3`, V8 + V7 fixes)

Every module below compiled individually on the dedicated Linux x86_64 build host with Lean 4.36.0-rc2 (`-j3`, `-M7000`, inside a cgroup scope with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, at most two Lean processes) against the single pinned `1b85fbcc301` HVZK object set plus the prior witness `.olean` cache. Every target exited with code 0, zero swaps, zero warnings, and zero forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`).

| Target module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (prefix) | Headline `#print axioms` |
|---|---:|---:|---:|---:|---|---|
| `E2ECompletenessRows` | 0 | 2.07 | 5,271,904 | 0 | `3bac9a81eb69a841` | `verifierSevenAllocsOK_of_completeness`, `claimsBoxOK_of_completeness`, `boxArrayFromVec8_lane12_of_completeness`, `binds_of_completeness`, `setReturnData_empty_and_72_of_completeness`, `txLevelStackHeight_require_ok_of_completeness`, `completeness_rows_jointly_satisfiable` (standard + frozen externals only; 0 forbidden) |
| `E2EWitnessV8Obstruction` | 0 | 3.33 | 7,086,040 | 0 | `678852c3313a306b` | `settleTrace32_native_implies_transfer_lamports_ok`, `transfer_lamports_boundary_allows_always_err`, `decode_master_account_implies_x2_borrow_ok`, `load_terminal_inputs_implies_x2_borrow_ok`, `terminalCallSucceeded_implies_x2_borrow_ok`, `poolBorrowCarried_allows_always_err`, `require_payer_and_system_program_implies_native_loader_ok`, `nativeInitializeTrace_implies_native_loader_ok`, `marker_address_implies_from_utf8_and_create_with_seed_and_x2_hash` (0 forbidden) |
| `E2ETheoremB6WitnessV7` (V7 fix) | 0 | 6.05 | 7,158,956 | 0 | `d43fa3e6081dce28` | `hkdf_ideal_holds_all_E`: 3; `witnessUadv7_strict_query_lower_bounds`: 59; `driver_fourRound7_visible`: 68; `nonvacuity_theoremB6_preGenesis_v7` (now including vault solvency + both bounds): 114 (0 forbidden) |
| `audit/AuditB7SelfProbes` (citation fix) | 0 | 4.57 | 7,089,376 | 0 | `5281947c3d4ad7d0` | All V7 self-probes re-checked with fixed line-42 citation (0 forbidden) |
| `E2EPayoutWitnessV8` | 0 | 4.66 | 7,143,412 | 0 | `892a78c405f0db28` | `realisticBudgets8_valid`: 2; `attKdfPoint8_injective_lt`: 3; `s0_preGenesis_v8_preInitClean`: 4; `payoutExecRunner_runtimeFaithful`, `payoutExecRunner_agaveExec_nonTerminal`, `payoutExecRunner_nonTerminal_fails_if_solanaSpec_fails`, `payoutExecRunner_direct_nonPool_commits`, `payoutExecRunner_terminal_folds_oracle_log_if_solanaSpec_fails`, `payoutExecRunner_wdr_commits_and_debits_vault`, `payoutExecRunner_double_spend_rejected_of_nodup`, `payoutExecRunner_sourceStart_of_completeness`, `cUnearned8_rejected` (0 forbidden) |
| `E2ETheoremA5WitnessV8` | 0 | 4.13 | 7,108,052 | 0 | `75e9ae5e95e306ab` | `fiveRoundSelect8_frames`, `fiveRoundSelect8_budgets`: 59 each; `nonvacuity_theoremA5_payout_v8`: 89 (0 forbidden) |
| `E2ETheoremB6WitnessV8` | 0 | 6.24 | 7,171,956 | 0 | `93c451c8faa1e726` | `witnessUadv8_strict_query_lower_bounds`: 59; `driver_fiveRound8_visible`: 68; `nonvacuity_theoremB6_payout_v8`: 114 (0 forbidden) |
| `audit/AuditB8SelfProbes` | 0 | 4.16 | 7,100,336 | 0 | `cbc0b2cbc3beedaf` | Headline checks on `theoremA5` (89), `theoremB6_unified` (114), `theoremB6_inMemory` (114): zero completeness rows, zero forbidden axioms; all V8 self-probes clean (0 forbidden) |


---

## 17. V9 Non-Vacuous Single-Oracle `H0` Payout Witnesses, Bounded Completeness Rows, and Full B6/B7/B8 Probe Rerun (`e2e-witness4`)

Status: **COMPILED — PENDING INDEPENDENT AUDIT**. All six new or updated modules on branch `e2e-witness4` (branched from `e2e-sound` `269eb6c4364`) compiled individually on the dedicated Linux build host (`-j3`, `-M7000`, inside a cgroup scope with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, at most two Lean processes) against the single pinned HVZK release object set (`1b85fbcc301`) plus the prior `.olean` cache. Every target exited with code 0, zero swaps, zero warnings, and zero forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`).

### 17.1 Scope and before/after comparison against `AUDIT-B8.md`

Per the binding owner decisions of 16 December 2026 and 17 December 2026 (after `AUDIT-B8.md`), the witness-only completeness row set in `proofs/end-to-end/E2ECompletenessRows.lean` is tightened to exact code-used bounds within Solana's 32 KiB heap and Agave's syscall caps, split so existence rows state only `.ok` while functional equalities live in separate Rust std value-preservation rows, and extended to every remaining external that blocks a `solanaSpec`-executed native-SOL payout. Every row is used exclusively in non-vacuity witnesses and never in `theoremA5`, `theoremB6_unified`, `theoremB6_inMemory`, or any soundness lemma. `SameHashBytes` remains **not** adopted.

| `AUDIT-B8.md` finding / job item | Before (Section 16, V8 `e2e-witness3`) | After (Section 17, V9 `e2e-witness4`) | Status |
|---|---|---|---|
| **B8-3 (CRITICAL): Vacuous `∀ H` withdrawal hypothesis (`AuditB8Indep.nonvacuity_A5_and_B6_payout_v8_hypotheses_false`)** | Both `nonvacuity_theoremA5_payout_v8` and `nonvacuity_theoremB6_payout_v8` assumed `hWdrCommit : ∀ H, terminalCallSucceeded ks.pool cWdr ((ShaCall.terminal cWdr).run dc lc H) = true` on a static `cWdr`, which entails `False` under `ContractAny` + `ContractReserve` via `H_bad`. | Both `nonvacuity_theoremA5_payout_v9` (`E2ETheoremA5WitnessV9.lean`) and `nonvacuity_theoremB6_payout_v9` (`E2ETheoremB6WitnessV9.lean`) assume `hWdrCommitH0` at **one fixed oracle `H0 : Bytes → State`** (`terminalCallSucceeded ks.pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true`), never `∀ H`. At any oracle `H` where `terminalCallSucceeded = false` (including `H_bad`), `txWdr` rolls back cleanly (`committed = false`), preserving `AgaveExecutesPoolEntrypointRow`, `FailedTransactionRow43`, vault solvency, and `Nodup` (`AuditB9SelfProbes.v9_defeats_B8_ProbeC_single_oracle_H0_not_refuted_by_B8_argument`). Separately, `E2EV9OracleBridge.v9_single_oracle_H0_from_prover_completeness` bridges `CompletenessRows20261217` to `CpAlign.freshWallet_published_oracle_exists_withdrawal` (exhibiting an oracle `H0` on which the honest withdrawal prover publishes and an accepted 55,815-byte proof under `AspisX1...verify_unobserved`). | **Proved** (pending independent audit) |
| **B8-1: `payoutExecRunner` oracle-trace fallback pays out when `solanaSpec` fails (`AuditB8Indep` Probes A1 & A2)** | When `processTraceAt7S solanaSpec` failed on a terminal call, `payoutExecRunner.postState` fell back to folding the oracle trace `out`, enabling a vault debit even when `solanaSpec` provably failed and falsifying `AgaveExecutesPoolEntrypointRow`. | `solanaSpecExecRunner` (`E2EPayoutWitnessV9.lean`) removes the oracle-trace fallback completely: when `processTraceAt7S solanaSpec` fails, `postState` returns `debitFee st payer 5000` with zero vault debit and zero data change (`solanaSpecExecRunner_no_payout_when_solanaSpec_fails`, defeating Probes A1 & A2 in `AuditB9SelfProbes`). Moreover, `AgaveExecutesPoolEntrypointRow` is **proved** across all 5 rounds and all oracles `H` from `hInitExec`, `hDepExec`, `hWdrExec`, `hDblFail`, and `hUnearned`, eliminating `hPoolExec` as an external hypothesis of both V9 headline witnesses. | **Proved** (pending independent audit) |
| **B8-2: Over-strong unbounded completeness Rows 4 & 8, conflated existence + equality, and unused rows (`AuditB8Indep` Probes B1a & B1b)** | Row 4 quantified over arbitrary-length `Vec Lane12` (forcing length `46` = `33,120 B > 32 KiB` and length `1,000,000` to succeed); Row 8 quantified over arbitrary `parts` (forcing `20,001` slices > Agave's `20,000`-slice cap to succeed); Rows 2, 4, and 5 combined `.ok` existence with value equality; Rows 6–8 were unused in the V8 witnesses. | `E2ECompletenessRows.lean` bounds `Vec Lane12` to `len ≤ 8` (`5,760 B < 32,768 B`), `Vec U8` to `len ≤ 1,024`, and `hashv` to `parts.val.length ≤ 8` with each slice `≤ 1,024 B` (admitting OOM-at-46 and Agave-cap-at-20,001 models, proved in `AuditB9SelfProbes.v9_defeats_B8_ProbeB1a_row7_allows_oom_at_46` and `v9_defeats_B8_ProbeB1b_row21_allows_agave_cap_at_20001`). Existence rows are split from implication-only Rust std value-preservation rows. Every single one of the 28 rows in `CompletenessRows20261217` is actively consumed (`all_28_completeness_rows_consumed`), individually consistent and refutable, and jointly consistent (`completeness_rows_20261217_jointly_consistent`). | **Proved** (pending independent audit) |
| **B8-4: 1-account 4-byte `"ASQ8"` stub `cUnearned8` (`AuditB8Indep` Probe D1)** | `cUnearned8` had 1 account and 4 bytes, rejected at `accounts.length ≤ 1` in `load_terminal_inputs_v1` before reaching the verifier (`ProgReadsBounded 0`). | Replaced by `GenuineUnearnedAttemptV9` (`E2EPayoutWitnessV9.lean`): a multi-account call (`3 ≤ cU.accounts.val.length`) passing `load_terminal_inputs_v1`, `is_native_sol_identity_v1`, and `plan_pair_forest_spend_layout_v1`, reaching the verifier CPI (`verifyTrace32S` → `VerifierCut.call ixU infosU nextU` → `Stage2.entry` → `verify_unobserved`) with a 55,815-byte forged proof (`proofU[0] = 0#u8 ≠ 'A'`) that is provably rejected inside `verify_unobserved` (`parse_packed_shape = .ok (.Err .Parse)`) across every oracle `H` (`forged_proof_rejected_by_verify_unobserved`, `genuine_unearned_rejected_at_verifier`). Budgeted at `1,587` SHA reads in B6 (`realisticOwnQ9 + 3 * 1,587 ≤ 2^25`). | **Proved** (pending independent audit) |
| **B8-5: Remaining opaque external blockers (`invoke_for_return_data_v1`, `try_borrow_data`, `transfer_lamports_v1`, `native_loader.id`, `Hash.to_bytes`, `from_utf8`, `create_with_seed`, etc.)** | `E2ECompletenessRows.lean` covered 11 externals; `E2EWitnessV8Obstruction.lean` and `AuditB8Indep` Probes E1/E2 documented the remaining un-adopted `AspisX2` externals blocking `processTraceAt7S solanaSpec`. | Per the 17 December 2026 owner decision, `E2ECompletenessRows.lean` adds bounded, source-cited, consistent, refutable completeness rows for every remaining blocker (28 rows total in `CompletenessRows20261217`, §17.2). | **Proved** for row consistency/consumption; full unassumed `solanaSpec` trace execution from raw bytes remains open (§17.6) |

### 17.2 Inventory of the 28 bounded witness-only rows (`E2ECompletenessRows.lean`)

Every row in `CompletenessRows20261217` is a named `Prop` (never a Lean `axiom`), labelled `COMPLETENESS` (or Rust std value-preservation split row) with its Rust std, Agave, or `solana-program` source citation. Each row is proved individually consistent (via an explicit model function) and refutable, and all 28 rows are proved simultaneously consistent (`completeness_rows_20261217_jointly_consistent`) and actively consumed (`all_28_completeness_rows_consumed`).

| # | Row name | External | Exact bound / scope | Consistency & refutability |
|---:|---|---|---|---|
| 1 | `X1VecTryReserveExactCompleteness` | `AspisX1.alloc.vec.Vec.try_reserve_exact` | 7 exact static verifier sizes summing to `25,015 B < 32,768 B` | `row1_x1TryReserve_consistent_and_refutable` |
| 2 | `X1VecIntoBoxedSliceCompleteness` | `AspisX1.alloc.vec.Vec.into_boxed_slice` | Existence (`.ok`) only, `v.val.length = 3` (`3 × 29 × 16 = 1,392 B`) | `rows2_3_x1IntoBox_consistent_and_refutable` |
| 3 | `X1VecIntoBoxedSliceValueRow` | `AspisX1.alloc.vec.Vec.into_boxed_slice` | Implication-only Rust std length preservation (`box.val.length = v.val.length`) | `rows2_3_x1IntoBox_consistent_and_refutable` |
| 4 | `X1BoxArrayTryFromCompleteness` | `AspisX1.BoxArray...try_from` | Existence (`.ok (.Ok seed)`) only, `box.val.length = 3` | `row4_x1BoxTryFrom_consistent_and_refutable` |
| 5 | `X1PoolProgramIdCompleteness` | `AspisX1.r1_pool_adapter.pool_program_id` | 32-byte compiled constant `.ok p` | `rows5_6_x1ProgramIds_consistent_and_refutable` |
| 6 | `X1RegistryProgramIdCompleteness` | `AspisX1.r1_pool_adapter.registry_program_id` | 32-byte compiled constant `.ok reg` | `rows5_6_x1ProgramIds_consistent_and_refutable` |
| 7 | `X2VecIntoBoxedSliceCompleteness` | `AspisX2.alloc.vec.Vec.into_boxed_slice` | Existence (`.ok`) only, `Vec Lane12` len `≤ 8` (`5,760 B < 32 KiB`) and `Vec U8` len `≤ 1,024` | `rows7_8_x2IntoBox_consistent_and_refutable` (OOM-at-46 model) |
| 8 | `X2VecIntoBoxedSliceValueRow` | `AspisX2.alloc.vec.Vec.into_boxed_slice` | Implication-only Rust std element preservation (`s.val = v.val`) | `rows7_8_x2IntoBox_consistent_and_refutable` |
| 9 | `X2BoxArrayTryFromCompleteness` | `AspisX2.BoxArray...try_from` | Existence (`.ok (.Ok arr)`) only, `Slice Lane12` len `= 8` | `rows9_10_x2BoxTryFrom_consistent_and_refutable` |
| 10 | `X2BoxArrayTryFromValueRow` | `AspisX2.BoxArray...try_from` | Implication-only Rust std element preservation (`arr.val = s.val`) | `rows9_10_x2BoxTryFrom_consistent_and_refutable` |
| 11 | `X2WriteAccountDataCompleteness` | `AspisX2.account_write.write_account_data_v1` | Writable account, in-bounds `[lo, hi]`, `hi - lo = bs.len ≤ 8,256 B` | `row11_writeData_consistent_and_refutable` |
| 12 | `X2TransferLamportsCompleteness` | `AspisX2.account_write.transfer_lamports_v1` | Distinct writable accounts, `amt ≤ from_lamports`, no `u64` overflow | `row12_transferLamports_consistent_and_refutable` |
| 13 | `X2TryBorrowDataCompleteness` | `AspisX2.solana_account_info.AccountInfo.try_borrow_data` | Account data length `≤ 65,536 B` | `rows13_14_borrow_deref_consistent_and_refutable` |
| 14 | `X2RefDerefCompleteness` | `AspisX2.core.cell.Ref...deref` | Existence (`.ok s`) on borrowed `Ref (Slice U8)` | `rows13_14_borrow_deref_consistent_and_refutable` |
| 15 | `X2AccountInfoLamportsCompleteness` | `AspisX2.solana_account_info.AccountInfo.impl.lamports` | Existence (`.ok lam`) on `AccountInfo` | `rows15_to_20_sdk_consistent_and_refutable` |
| 16 | `X2RentMinimumBalanceCompleteness` | `AspisX2.solana_rent.Rent.minimum_balance` | Account size `len ≤ 10,240 B` (covers `0, 208, 384, 768, 8,256`) | `rows15_to_20_sdk_consistent_and_refutable` |
| 17 | `X2RentIsExemptCompleteness` | `AspisX2.solana_rent.Rent.is_exempt` | Account size `len ≤ 10,240 B` | `rows15_to_20_sdk_consistent_and_refutable` |
| 18 | `X2NativeLoaderIdCompleteness` | `AspisX2.solana_sdk_ids.native_loader.id` | Static pubkey constant `.ok nl` | `rows15_to_20_sdk_consistent_and_refutable` |
| 19 | `X2SetReturnDataCompleteness` | `AspisX2.solana_program.program.set_return_data` | `s.val.length ≤ 1,024 B` (`MAX_RETURN_DATA`) | `rows15_to_20_sdk_consistent_and_refutable` |
| 20 | `X2TxLevelStackHeightCompleteness` | `AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT` | Constant `= .ok 1#usize` | `rows15_to_20_sdk_consistent_and_refutable` |
| 21 | `SharedSha256HashvCompleteness` | `solana_sha256_hasher.hashv` | `parts.val.length ≤ 8`, each slice `≤ 1,024 B` (well under Agave's `20,000`-slice cap) | `rows21_to_25_hash_pda_consistent_and_refutable` (cap-20,000 model) |
| 22 | `X2HashToBytesCompleteness` | `AspisX2.solana_hash.Hash.to_bytes` | Fixed 32-byte conversion `.ok bs` | `rows21_to_25_hash_pda_consistent_and_refutable` |
| 23 | `X2FromUtf8Completeness` | `AspisX2.core.str.converts.from_utf8` | Lowercase ASCII hex slices of length `≤ 32` (`bs[i] ∈ '0'..'9' ∪ 'a'..'f'`) | `rows21_to_25_hash_pda_consistent_and_refutable` |
| 24 | `X2PubkeyCreateWithSeedCompleteness` | `AspisX2.solana_pubkey.Pubkey.create_with_seed` | Owner `pool`, seed length `≤ 32 B` (`MAX_SEED_LEN`) | `rows21_to_25_hash_pda_consistent_and_refutable` |
| 25 | `X2PubkeyFindProgramAddressCompleteness` | `AspisX2.solana_pubkey.Pubkey.find_program_address` | `seeds.val.length ≤ 4`, each seed `≤ 32 B` (`MAX_SEEDS = 16`, `MAX_SEED_LEN = 32`) | `rows21_to_25_hash_pda_consistent_and_refutable` |
| 26 | `X2InvokeForReturnDataCompleteness` | `AspisX2.account_write.invoke_for_return_data_v1` | Verifier CPI at fixed oracle `H0` when `Stage2.entry (finish (dig H0))` succeeds (`len ≤ 1,024 B`) | `rows26_to_28_cpi_consistent_and_refutable` |
| 27 | `X2InvokeSignedCopyOwnerAndAccountCompleteness` | `AspisX2.account_write.invoke_signed_copy_owner_and_account_v1` | System-program signed CPI (`ix.program_id = system`), `data ≤ 128 B`, `infos ≤ 4`, `seeds ≤ 3` | `rows26_to_28_cpi_consistent_and_refutable` |
| 28 | `X2InvokeCopyTwoCompleteness` | `AspisX2.account_write.invoke_copy_two_v1` | System-program unsigned CPI (`ix.program_id = system`), `data ≤ 128 B`, `infos ≤ 4` | `rows26_to_28_cpi_consistent_and_refutable` |

### 17.3 Single-oracle `H0` vacuity fix and audit of every `H`-quantified hypothesis

Every hypothesis of `nonvacuity_theoremA5_payout_v9` and `nonvacuity_theoremB6_payout_v9` that quantifies over the random oracle `H : Bytes → State` was inspected against `AuditB8Indep.forall_H_terminalCallSucceeded_false`:

1. **`hWdrCommitH0`** (NOT quantified over `H`): states `terminalCallSucceeded ks.pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true` at **one fixed oracle `H0`** only. `AuditB9SelfProbes.v9_defeats_B8_ProbeC_single_oracle_H0_not_refuted_by_B8_argument` proves that `H_bad` (where `terminalCallSucceeded = false`) simply yields `H0 ≠ H_bad` and cleanly rolls back `txWdr` at `H_bad` without contradicting any V9 hypothesis.
2. **`hDblFail : ∀ H, terminalCallSucceeded ks.pool cDbl ((ShaCall.terminal cDbl).run dc lc H) = false`**: asserts rejection (not acceptance) across all `H`, consistent with `cDbl` failing in `prepareTerminal` on an already-occupied nullifier marker account before invoking the verifier CPI (so `H` is never queried).
3. **`hUnearned.hStage2Reaches : ∀ H, Stage2.entry (Stage2.finish (dig H)) ... = Stage2.finish (dig H) stmtU pubU proofU`**: `Stage2.entry` does not evaluate its `finish` continuation (or query `H`) during account/header decoding, so reaching `Stage2.finish (dig H)` is oracle-independent; inside `finish`, `verify_unobserved (dig H)` rejects the forged 55,815-byte proof at `parse_packed_shape` for every `H`.
4. **`hRoots`, `hRetAttr`, `hCopyVis`**: the adopted headline runtime rows of `theoremA5`/`theoremB6_*`, guarded by `t.1.committed = true`. On committed rounds (`txInit`, `txDep`, and `txWdr` when committed), `solanaSpecExecRunner` executes the `H`-independent `processTraceAt7S solanaSpec` trace; at `H_bad`, `txWdr`, `txDbl`, and `txUnearned` all roll back (`committed = false`) so these rows are not invoked on them.
5. **`hInitBody`**: on `txInit` (`AS8I`), `initializeTrace solana ...` does not depend on `H`, and `(rowsAtOracle rows dc lc H).unsigned`/`signed` equal `rows.unsigned`/`signed`.
6. **`hPoolExec`**: eliminated completely as an assumption; `AgaveExecutesPoolEntrypointRow` is **proved** across all 5 rounds and all `H`.
7. **`hF1CR` (and `hROM`, `hCR` in B6)**: the adopted cryptographic hardness bounds of `theoremA5` and `theoremB6_*`.

### 17.4 No-use-in-soundness verification

1. **Repository grep across `proofs/`**: searching for `E2ECompletenessRows`, `CompletenessRows`, `CompletenessRows20261217`, and `CompletenessFor` matches **only** witness, obstruction, bridge, and audit files (`E2ECompletenessRows.lean`, `E2EPayoutWitnessV8/V9.lean`, `E2ETheoremA5WitnessV8/V9.lean`, `E2ETheoremB6WitnessV8/V9.lean`, `E2EV9OracleBridge.lean`, `E2EWitnessV8Obstruction.lean`, `audit/AuditB8Indep.lean`, `audit/AuditB8SelfProbes.lean`, `audit/AuditB9SelfProbes.lean`). Zero occurrences in `E2ETheoremA5.lean`, `E2ETheoremB6.lean`, or any soundness dependency.
2. **`#print axioms` on headline theorems (`audit/AuditB9SelfProbes.lean`)**:
   - `AspisE2E.TheoremA.theoremA5`: **89 axioms** (unchanged; zero completeness rows, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `SameHashBytes`).
   - `AspisE2E.TheoremB6.theoremB6_unified`: **114 axioms** (unchanged; zero completeness rows, zero forbidden axioms).
   - `AspisE2E.TheoremB6.theoremB6_inMemory`: **114 axioms** (unchanged; zero completeness rows, zero forbidden axioms).

### 17.5 Rerun of every `AuditB6Indep`, `AuditB7Indep`, and `AuditB8Indep` probe against V9 (`audit/AuditB9SelfProbes.lean`)

| Original probe | Result against V9 | V9 evidence / explanation |
|---|---|---|
| `AuditB6Indep.s0_v6_not_preInitClean` / `poolTreeStateInv_not_preInitClean` / `nonvacuity_A5_B6_sourceStart_false` | **FAILS** | `v9_rerun_all_B6_B7_probes`: `PreInitClean ks.pool masterBytes (s0_preGenesis_v9 ks)` and `¬ PoolTreeStateInv ... (s0_preGenesis_v9 ks)`; `solanaSpecExecRunner_sourceStart_of_completeness` constructs `SourceStart` directly. |
| `AuditB6Indep.processTraceAt7S_deposit_singleton_false` / `withdrawal_singleton_false` | **FAILS** | `solanaSpecExecRunner_dep_commits` (`2 ≤ logDep.length`) and `solanaSpecExecRunner_wdr_commits_at_H0_and_debits_vault` (`4 ≤ logWdr.length`, `verifierRecords logWdr ≠ []`). |
| `AuditB6Indep.poolExecRunner_direct_always_fails` / `AuditB7Indep.preGenesisExecRunner_direct_always_fails` | **FAILS** | `v9_rerun_all_B6_B7_probes` (`solanaSpecExecRunner_direct_nonPool_commits`): non-Pool `.direct` commits (`committed = true`). |
| `AuditB6Indep.witness_budgets_and_magic_check` / `AuditB7Indep.v7_budgets_attQuery7_and_rent_check` | **FAILS** | `v9_rerun_all_B6_B7_probes`: `1,000,000,000 ≥ 111,805,440 + 25,000`, `realisticOwnQ9 + 3 * 1,587 ≤ 2^25`, pairwise-distinct `attKdfPoint9 0..15`, strict lower bounds (`witnessUadv9_strict_query_lower_bounds`). |
| `AuditB6Indep.realWalletPhi6_breaks_hkdf_distinguisher` / `AuditB7Indep.v7_phi_ideal_full_support_and_zero_eps` | **Relative non-vacuity retained** | `Phi_real := Phi_ideal` satisfies `HKDFKeyIndependence` at `ε = 0, t = 0, Q_hkdf = 0` (recorded transparently as relative non-vacuity; `realWalletPhi6` remains obstructed at 1 bit of entropy). |
| `AuditB7Indep.preGenesisExecRunner_nonTerminal_commits_even_if_solanaSpec_fails` / `empty_deposit_commits_while_solanaSpec_fails` | **FAILS** | `v9_defeats_B7_Probe1d_empty_deposit_rolls_back`: empty-accounts 4-byte `"AS8D"` provably fails `processTraceAt7S solanaSpec` AND rolls back (`committed = false`, `res.2 = debitFee`). |
| `AuditB7Indep.v7_uncommitted_wdr_zero_payouts_zero_nullifiers` / `not_claimsBoxOK_forces_v7_zero_payouts` | **FAILS** | At `H0`, both V9 witnesses commit `txWdr` via `processTraceAt7S solanaSpec`, emit `nWdr ∈ committedNullifiersForMaster`, and strictly debit `ks.vault`; `CompletenessRows20261217` derives `ClaimsBoxOK`. |
| `AuditB8Indep` Probe A1 (`payoutExecRunner_pays_out_when_solanaSpec_provably_fails_concrete`) | **FAILS** | `v9_defeats_B8_ProbeA1_concrete_solanaSpec_fail_no_payout`: on the exact 1-account `"ASQ8"` call + synthetic `TRANSFER_LAMPORTS` answer, `solanaSpec` provably fails and `solanaSpecExecRunner` performs zero vault debit and zero payout (`res.2 = debitFee`). |
| `AuditB8Indep` Probe A2 (`payoutExecRunner_genuine_oracle_run_pays_out_when_env_fails_solanaSpec`) | **FAILS** | `v9_defeats_B8_ProbeA2_genuine_oracle_run_env_fail_no_payout`: with `envFail` (`stackHeight := .fail .panic`), `solanaSpec` provably fails and `solanaSpecExecRunner` performs zero payout (never folds `out`). Moreover, `AgaveExecutesPoolEntrypointRow` is proved across all 5 rounds and all `H`. |
| `AuditB8Indep` Probe B1a (`completeness_row4_forces_oversized_heap_vec_ok`) | **FAILS** | `v9_defeats_B8_ProbeB1a_row7_allows_oom_at_46`: exhibits an OOM-at-46 model returning `.fail .panic` on `Vec Lane12` length `≥ 46` (and `1,000,000`) while satisfying both bounded Row 7 and Rust std value-preservation Row 8. |
| `AuditB8Indep` Probe B1b (`completeness_row8_forces_unbounded_slice_hashv_ok`) | **FAILS** | `v9_defeats_B8_ProbeB1b_row21_allows_agave_cap_at_20001`: exhibits an Agave-20,000-cap model returning `.fail .panic` at `20,001` slices while satisfying bounded Row 21. |
| `AuditB8Indep` Probe B1c (`completeness_row1_heap_sum_under_32kib`) | **VERIFIED & EXTENDED** | `v9_verifies_B8_ProbeB1c_and_joint_consistency`: `25,015 < 32,768`, `5,760 < 32,768`, `8 < 20,000`, and all 28 rows are jointly consistent. |
| `AuditB8Indep` Probes C1/C2/C3 (`forall_H_stage2_entry_ok_false`, `forall_H_terminalCallSucceeded_false`, `nonvacuity_A5_and_B6_payout_v8_hypotheses_false`) | **FAILS against V9** | `v9_defeats_B8_ProbeC_programmed_oracle_separates_H0_and_Hbad`, `v9_abstract_nonrefutation_separation`, and `v9_defeats_B8_ProbeC_single_oracle_H0_not_refuted_by_B8_argument`: V9 never assumes `∀ H, terminalCallSucceeded = true`; at `H_bad`, `H0 ≠ H_bad` and `txWdr` cleanly rolls back with `AgaveExecutesPoolEntrypointRow` and `FailedTransactionRow43` preserved. |
| `AuditB8Indep` Probe D1 (`cUnearned8_rejected_at_account_count_before_verifier`) | **FAILS** | `v9_defeats_B8_ProbeD1_genuine_unearned_reaches_and_fails_verifier`: `GenuineUnearnedAttemptV9` has `3 ≤ accounts.val.length` (`¬ ≤ 1`), passes `load_terminal_inputs_v1` and `plan_pair_forest_spend_layout_v1`, reaches `Stage2.entry` / `verify_unobserved` with a 55,815-byte proof, and is rejected inside `verify_unobserved` (`parse_packed_shape = .ok (.Err .Parse)`). |
| `AuditB8Indep` Probes E1/E2 (omitted CPI & borrow blockers) | **COVERED BY 17 DEC ROWS** | `invoke_for_return_data_v1`, `try_borrow_data`, `Ref.deref`, and all other remaining `AspisX2` blockers are covered by individual bounded, consistent, refutable rows in `CompletenessRows20261217` (Rows 12–28). |

### 17.6 Honest list of remaining open items on the V9 witnesses

- **Unassumed concrete byte-level `solanaSpec` trace construction**: while `CompletenessRows20261217` covers all 28 external blockers with bounded, consistent rows and `E2EV9OracleBridge` bridges prover completeness to `verify_unobserved (dig H0)`, constructing concrete 15-account byte buffers and deriving `hInitExec`, `hDepExec`, `hWdrExec`, `hWdrCommitH0`, and `GenuineUnearnedAttemptV9` without existential hypotheses from `CompletenessRows20261217` alone remains open (note `SameHashBytes` is intentionally not adopted).
- **Historical V8 files**: rewriting `E2ECompletenessRows.lean` per the 17 December 2026 decision replaced `CompletenessRows20261216` with `CompletenessRows20261217`; the historical V8 witness/audit modules (`E2EPayoutWitnessV8.lean`, `E2ETheoremA5WitnessV8.lean`, `E2ETheoremB6WitnessV8.lean`, `E2EWitnessV8Obstruction.lean`, `audit/AuditB8SelfProbes.lean`, `audit/AuditB8Indep.lean`) were left untouched as historical records and target the superseded V8 `E2ECompletenessRows` definitions.
- **Carried-over witness-level parameters**: `hInitBody` (`indexedBodyRows` on `txInit`), `hWdrDepth` / `hDblDepth` / `hUnearnedDepth` in B6 (`ProgReadsBounded 1587` due to `Classical.choose` in `TerminalCall.canonicalProgram`), and relative non-vacuity for `HKDFKeyIndependence` via `Phi_real := Phi_ideal` at `ε = 0` (`AuditB7Indep.v7_phi_ideal_full_support_and_zero_eps`).
- **Unchanged headline-theorem open items**: `SameHashBytes` and `ClaimsBoxOK` (not adopted in soundness), whole-log `honestBook` exclusion (`AuditB5Indep.laterCheck_b5`), chain-adaptive schedules (`M-F2-2`), multi-instruction transactions, SPL vaults, SBF compiler refinement, and syntactic metering of pure-continuation Poseidon2/HKDF work (`O-prob`).

### 17.7 Single-file compilation and `#print axioms` audit receipts (`e2e-witness4`, V9)

Every module below compiled individually on the dedicated Linux x86_64 build host with Lean 4.36.0-rc2 (`-j3`, `-M7000`, inside a cgroup scope with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, at most two Lean processes) against the single pinned `1b85fbcc301` HVZK object set plus the prior `.olean` cache. Every target exited with code 0, zero swaps, zero warnings, and zero forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`).

| Target module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (prefix) | Headline `#print axioms` |
|---|---:|---:|---:|---:|---|---|
| `E2ECompletenessRows` | 0 | 2.97 | 5,104,520 | 0 | `17e849e12e822859` | All 28 bounded/split rows, consistency/refutability theorems, `completeness_bounds_within_solana_caps`, `completeness_rows_20261217_jointly_consistent`, and derivation lemmas (standard + frozen externals only; 0 forbidden) |
| `E2EPayoutWitnessV9` | 0 | 5.92 | 6,973,400 | 0 | `b962644cb37a9318` | `realisticBudgets9_valid`: 2; `s0_preGenesis_v9_preInitClean`: 4; `solanaSpecExecRunner_runtimeFaithful`, `solanaSpecExecRunner_no_payout_when_solanaSpec_fails`, `solanaSpecExecRunner_agaveExec_nonTerminal`, `solanaSpecExecRunner_agaveExec_terminal_of_solanaSpec`, `solanaSpecExecRunner_nonTerminal_fails_if_solanaSpec_fails`, `solanaSpecExecRunner_direct_nonPool_commits`, `solanaSpecExecRunner_all_tx_preprocessing`, `solanaSpecExecRunner_sourceStart_of_completeness`, `solanaSpecExecRunner_wdr_commits_at_H0_and_debits_vault`, `solanaSpecExecRunner_double_spend_rejected_of_nodup`, `forged_proof_rejected_by_verify_unobserved`, `genuine_unearned_rejected_at_verifier`, `all_28_completeness_rows_consumed` (0 forbidden) |
| `E2ETheoremA5WitnessV9` | 0 | 5.10 | 6,895,260 | 0 | `5647d5487e965158` | `fiveRoundSelect9_frames`, `fiveRoundSelect9_budgets`: 59 each; `nonvacuity_theoremA5_payout_v9`: 89; `AspisE2E.TheoremA.theoremA5`: 89 (0 completeness rows, 0 forbidden) |
| `E2ETheoremB6WitnessV9` | 0 | 7.42 | 6,966,300 | 0 | `9c29a16afeed407e` | `witnessUadv9_strict_query_lower_bounds`: 59; `driver_fiveRound9_visible`: 68; `nonvacuity_theoremB6_payout_v9`: 114; `theoremB6_inMemory`: 114; `theoremB6_unified`: 114 (0 completeness rows, 0 forbidden) |
| `E2EV9OracleBridge` | 0 | 3.06 | 6,664,460 | 0 | `e1ba19ff2839b17a` | `v9_single_oracle_H0_from_prover_completeness` (standard + frozen externals only; 0 forbidden) |
| `audit/AuditB9SelfProbes` | 0 | 4.83 | 6,921,208 | 0 | `cf60057e4de23692` | All 11 V9 self-probes clean; headline checks on `theoremA5` (89), `theoremB6_unified` (114), `theoremB6_inMemory` (114): zero completeness rows, zero forbidden axioms |


---

## 18. Job `gm-e2ewitness5` (18 December 2026): Repaired `CompletenessRows20261218`, Joint Model With Carried Rows, Derivable V10 Components, and Formal HARD ACCEPTANCE Obstructions

### 18.1 Outcome Summary Under the HARD ACCEPTANCE RULE

The independent audit of V9 (`docs/end-to-end/AUDIT-B9.md`, `proofs/end-to-end/audit/AuditB9Indep.lean`) established that both V9 top-level payout witnesses were vacuous because no `AS8C` checkpoint creation preceded `ASQ8`, while execution, commitment, double-spend rejection, and unearned rejection were supplied through free hypotheses (`hInitExec`, `hDepExec`, `hWdrExec`, `hWdrCommitH0`, `hDblFail`, `hUnearned`). Under the binding **HARD ACCEPTANCE RULE** for `gm-e2ewitness5`, payout non-vacuity theorems for `theoremA5` and `theoremB6_inMemory` may take only `rows : CompletenessRows20261218` and the owner-adopted runtime rows already present in the headline theorems, with no execution hypotheses, no free oracle, and no free state. Whenever an execution fact cannot be derived from concrete terms, `processTraceAt7S solanaSpec`, `CompletenessRows20261218`, and the adopted runtime rows alone, the rule requires stopping and proving the exact external or definition that blocks it rather than adding a hypothesis.

Applying that rule strictly yields three concrete results recorded in four newly compiled modules (`E2ECompletenessRowsV10.lean`, `E2EWitnessV10Obstruction.lean`, `E2EWitnessV10Components.lean`, and `audit/AuditB10Probes.lean`):

1. **PROVED (Repaired 29-row bundle `CompletenessRows20261218` and joint satisfiability with all adopted runtime rows, `PoolBorrowCarried`, and `PoolLamportsCarried`)**: every defect in Rows 11, 23, and 26 to 28 identified by `AUDIT-B9` is repaired, the missing `invoke_signed_copy_v1` row (Row 29) is added, Rows 3, 8, and 10 are isolated in a dedicated `StdValuePreservationRows20261218` sub-structure, every repaired and added row is proved individually consistent and refutable, and a single coherent model satisfies all 29 rows jointly with every adopted runtime row including `PoolBorrowCarried` and `PoolLamportsCarried` on non-empty data and non-zero lamports (defeating Probe C4).
2. **PROVED (Genuinely derivable witness components with zero assumed execution hypotheses)**: the 6-round pre-genesis history skeleton (`AS8I -> AS8D -> AS8C -> ASQ8(payout) -> ASQ8(double-spend) -> ASQ8(unearned)`) advances the checkpoint history from `[]` to `[ckpt0]` (fixing B9-1); `stepTx` agreement with `processTraceAt7S solanaSpec` and `AgaveExecutesPoolEntrypointRow` is derived on every round where `terminalCallSucceeded` matches `solanaSpec` (Requirement 2 / B9-3); setting `g := H0` places `H0` strictly inside the support of `campaignMass S H0` with strictly positive probability mass (Requirement 4, defeating Probe A2); occupied-marker double-spend rejection is derived directly from `AspisX2.nullifier.classify_nullifier_marker_account_v1` and `recheck_pair_forest_nullifier_marker_v1` under adopted `PoolBorrowCarried` and `poolPubkeyEq` with zero `hDblFail` assumption (fixing B9-6); and a concrete 55,815-byte forged proof (`nvProofSlice nvData n0 n1 n2`) is proved to pass both `parse_packed_shape` and `canonical_scan` before failing cryptographically inside `verify_unobserved` (Requirement 5, defeating Probe E1).
3. **BLOCKED / PROVED OBSTRUCTIONS (Zero-hypothesis concrete payout witnesses for `theoremA5` and `theoremB6_inMemory`)**: no new vacuous or hypothesis-bearing V10 top-level witness theorem was added. Instead, `E2EWitnessV10Obstruction.lean` proves machine-checked obstruction theorems establishing why concrete executions of `AS8I`, `AS8D`, `AS8C`, and `ASQ8` cannot be derived from `CompletenessRows20261218` and the headline theorems' adopted runtime rows alone.

### 18.2 Repaired `CompletenessRows20261218` Inventory (`proofs/end-to-end/E2ECompletenessRowsV10.lean`)

`CompletenessRows20261218` bundles 26 bounded existence-only `COMPLETENESS` rows together with a clearly separated sub-structure `StdValuePreservationRows20261218` containing the 3 Rust `std` implication-only value-preservation rows (Rows 3, 8, and 10). None of these 29 rows appears in `theoremA5`, `theoremB6_unified`, `theoremB6_inMemory`, or any soundness lemma.

Rows 1 to 10, 12 to 22, 24, and 25 retain their bounded definitions from Section 17 (`E2ECompletenessRows.lean`), with Rows 3, 8, and 10 structurally separated into `StdValuePreservationRows20261218` (`row3_x1IntoBoxVal`, `row8_x2IntoBoxVal`, `row10_x2BoxTryFromVal`). The six repaired or newly added rows are:

| Row | Lean definition (`AspisE2E.CompletenessRowsV10`) | External & source citation | Exact bound & precondition in Lean | Audit status |
|---:|---|---|---|---|
| 11 | `X2WriteAccountDataCompletenessV10` | `AspisX2.account_write.write_account_data_v1` (`AspisX2/FunsExternal.lean:544`); `programs/aspis-pool/src/account_write.rs:21-28`, `solana-account-info 2.3.0/src/lib.rs:127` | `acc.is_writable = true`, `lo.val ≤ hi.val`, `hi.val - lo.val = bs.val.length`, `hi.val ≤ (cellBytes acc.data).val.length`, **`bs.val.length ≤ 8256`** (exact max Pool write: `8,256 B` root history page) | Tightened to match ledger verbatim; consistent & refutable (`row11_v10_consistent_and_refutable`) |
| 23 | `X2FromUtf8CompletenessV10` | `AspisX2.core.str.converts.from_utf8` (`AspisX2/FunsExternal.lean:210`); `library/core/src/str/converts.rs:89` | `s.val.length ≤ 32`, `∀ b ∈ s.val, isLowerHexByte b` (`(48 ≤ b.val ∧ b.val ≤ 57) ∨ (97 ≤ b.val ∧ b.val ≤ 102)`, exact `'0'..'9' ∪ 'a'..'f'`) | Rejects NUL byte `0#u8` (fixes Probe C3); consistent & refutable (`row23_v10_consistent_refutable_and_rejects_nul`) |
| 26 | `X2InvokeForReturnDataCompletenessV10` | `AspisX2.account_write.invoke_for_return_data_v1` (`AspisX2/FunsExternal.lean:602`); `programs/aspis-pool/src/account_write.rs:228-235`, Agave `SyscallInvokeSignedRust` / `SyscallGetReturnData` (`MAX_RETURN_DATA = 1024`) | **`ix.accounts.val.length = 7`**, `4 ≤ ix.data.val.length ≤ 1024`, **`infos.val.length = 7`**, `paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned, clock)`, `Stage2.entry (Stage2.finish (dig H0)) ix.program_id owned ix.data.slice clock = .ok (.Ok bytes)` | Respects `ix.accounts`, rejects empty metas (fixes Probe C2); parametric unconditional consistency & refutability (`row26_v10_consistent_and_refutable`) plus concrete refutability (`row26_v10_concrete_refutable_of_accepting_call`) |
| 27 | `X2InvokeSignedCopyOwnerAndAccountCompletenessV10` | `AspisX2.account_write.invoke_signed_copy_owner_and_account_v1` (`AspisX2/FunsExternal.lean:584`); `programs/aspis-pool/src/account_write.rs:168-191`, Agave `programs/system/src/system_processor.rs`, `solana-pubkey 2.4.0/src/lib.rs` (`MAX_SEEDS = 16`, `MAX_SEED_LEN = 32`) | `ix.program_id = system`, **`4 ≤ ix.data.val.length ≤ 256`**, **`2 ≤ ix.accounts.val.length ≤ 8`**, **`2 ≤ infos.val.length ≤ 8`**, **`ValidSignerSeedsV10 seeds`** (`seeds.val.length ≤ 2`, every inner slice `≤ 16`, every seed `≤ 32`), `owner_idx ≠ copy_idx`, target `copy_idx` writable in `ix.accounts` | Rejects empty System instructions, oversized `100 × 100` seeds, and aliasing indices (fixes Probe C1a); consistent & refutable (`rows27_to_29_v10_consistent_and_refutable`) |
| 28 | `X2InvokeCopyTwoCompletenessV10` | `AspisX2.account_write.invoke_copy_two_v1` (`AspisX2/FunsExternal.lean:567`); `programs/aspis-pool/src/account_write.rs:113-143`, Agave `programs/system/src/system_processor.rs` | `ix.program_id = system`, **`4 ≤ ix.data.val.length ≤ 64`**, **`2 ≤ ix.accounts.val.length ≤ 4`**, **`2 ≤ infos.val.length ≤ 4`**, **`first_idx ≠ second_idx`**, both targets writable in `ix.accounts` | Rejects empty System instructions and aliasing indices (fixes Probe C1b); consistent & refutable (`rows27_to_29_v10_consistent_and_refutable`) |
| 29 (NEW) | `X2InvokeSignedCopyCompletenessV10` | `AspisX2.account_write.invoke_signed_copy_v1` (`AspisX2/FunsExternal.lean:576`); `programs/aspis-pool/src/account_write.rs:146-165`, `programs/aspis-pool/src/processor.rs:892,925`, Agave `programs/system/src/system_processor.rs`, `solana-pubkey 2.4.0/src/lib.rs` | `ix.program_id = system`, **`4 ≤ ix.data.val.length ≤ 256`**, **`2 ≤ ix.accounts.val.length ≤ 8`**, **`2 ≤ infos.val.length ≤ 8`**, **`ValidSignerSeedsV10 seeds`** (`≤ 2` outer, `≤ 16` inner, `≤ 32` bytes), `account_idx.val < infos.val.length`, target `account_idx` writable in `ix.accounts` | Adds missing nullifier-marker creation CPI row; writability guard matches Agave privilege checks and couples cleanly with `CopyOwnerAndAccountFrame` and `SignedCopyCpiReadbackRow32`; consistent & refutable (`rows27_to_29_v10_consistent_and_refutable`) |

**Joint satisfiability with all adopted runtime rows (defeating Probe C4)**:
- `completeness_rows_20261218_jointly_consistent_with_adopted_rows` (`E2ECompletenessRowsV10.lean`) constructs one coherent model tuple satisfying all 29 rows of `CompletenessRows20261218` simultaneously with `PoolBorrowCarriedFor` (using `borrowFn a = .ok (.Ok (mkRef (cellBytes a.data)), fun _ => ())` and `derefFn r = .ok (readRef r)`), `PoolLamportsCarriedFor` (using `lamFn a = .ok (cellLamports a.lamports)`), `DataIsEmptyLinkFor` (`isEmptyFn a = .ok (decide ((cellBytes a.data).val = []))`), `RuntimeLogReturnsFor`, `AllocatePreservesOwnerRow`, `CopyOwnerAndAccountFrameFor`, `PreprocessFeePayerOwnerRow`, `SignedCopyCpiReadbackRow32`, `CpiReturnDataAttributionRowFor` (with a 792-byte return buffer), `AgaveExecutesPoolEntrypointRowFor`, `TransferLamportsPoolFnV2For` (with exact debit/credit lamport arithmetic), and `PoolWriteDataFrameFor`, while simultaneously panicking on `Vec Lane12` length 46 (32 KiB Solana heap OOM) and on `hashv` with 20,001 slices (Agave syscall cap).
- `completeness_rows_20261218_concrete_carrier_model_sat` (`E2ECompletenessRowsV10.lean`) proves the same carried-row joint satisfiability with zero free parameters on concrete Lean carrier types, exhibiting a 384-byte Pool-owned account with `5,000,000` lamports and a 0-byte System-owned payer account with `1,000,000,000` lamports.

### 18.3 Machine-Checked Obstructions Blocking Zero-Hypothesis Concrete Execution (`proofs/end-to-end/E2EWitnessV10Obstruction.lean`)

Every obstruction below is proved directly in Lean against the frozen `AspisX2` and `AspisX1` translations and `E2EHarvestCampaignTrace.stepTx`:

1. **Obstruction 1 (Uninhabited and unconstrained opaque carrier `axiom` types, `AspisX2/TypesExternal.lean:29,36,64,71`, `AspisX1/TypesExternal.lean:29,57`)**:
   - `AspisX2.alloc.rc.Rc` and `AspisX2.core.cell.RefCell` appear in `AccountInfo.{lamports, data}` (`AspisX2/Types.lean:1167-1168`) and nowhere as the return type of any function in `AspisX2/FunsExternal.lean`, `AspisX1/FunsExternal.lean`, or `AspisShared/FunsExternal.lean`.
   - `rc_refcell_empty_blocks_account_info`: interpreting `Rc (RefCell (Slice U8))` as `Empty` leaves `AccountInfoModel RcLam Empty` uninhabited (`IsEmpty`), while every function-valued external row over `AccountInfoModel` holds vacuously.
   - `rc_refcell_unit_forces_constant_cellBytes`: interpreting `Rc (RefCell (Slice U8))` as `Unit` forces `cellBytes` to be constant across all accounts, making it impossible to assign distinct byte lengths to `master` (`384 B`) and `lane` (`768 B`), or `proof` (`56,503 B`) and `vault` (`0 B`).
   - `ref_unit_incompatible_with_nonconstant_poolBorrowCarried`: interpreting opaque `AspisX2.core.cell.Ref (Slice U8)` as `Unit` makes `X2TryBorrowDataCompleteness + X2RefDerefCompleteness + PoolBorrowCarried` unsatisfiable whenever two accounts carry distinct byte slices.

2. **Obstruction 2 (Uncovered opaque `FunsExternal` functions and one-way `DataIsEmptyLink`)**:
   - `classify_unoccupied_marker_implies_data_is_empty_true` (`AspisX2/Funs.lean:14632`) and `fresh_account_creation_implies_data_is_empty_true` (`AspisX2/Funs.lean:18424`): both unoccupied-marker `ASQ8` and fresh PDA creation in `AS8I`/`AS8C` unconditionally require `AspisX2.solana_account_info.AccountInfo.data_is_empty acc = .ok true`.
   - `data_is_empty_link_allows_always_false`: adopted `DataIsEmptyLink` (`E2EAdopted20261213.lean:265`) is implication-only (`= .ok true -> empty`) and is satisfied by `fun _ => .ok false` on every `cellBytes` and every account slice, blocking every `AS8I`, `AS8C`, and first-time `ASQ8`.
   - `create_or_allocate_pda_implies_rent_get_ok` (`AspisX2/Funs.lean:30325`): every `AS8I` and `AS8C` PDA creation unconditionally requires opaque `AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent)` (`AspisX2/FunsExternal.lean:537`), which is absent from `CompletenessRows20261218` and all adopted runtime rows.
   - `require_program_owned_zeroed_copy_implies_exact_len_and_is_exempt_true` (`AspisX2/Funs.lean:15829-15869`): every `AS8I` and `AS8C` creation checks `copy.copied_data.val.length = exact_bytes.val`, `page_bytes_are_zero = .ok true`, and `Rent.is_exempt = .ok true`.
   - Additional uncovered opaque externals on `AS8I`/`AS8D`/`AS8C`/`ASQ8` paths (none covered by `CompletenessRows20261218` or the headline theorems' adopted rows): `AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne` (`AspisX2/FunsExternal.lean:31`, 18 call sites), `Shared0Slice.Insts.CoreCmpPartialEqArray.ne` (`:63`), `core.slice.Slice.chunks` (`:202`), `Chunks.next` (`:192`), `core.array.Array.each_ref` (`:83`), `core.array.Array.map` (`:73`), `Option.unwrap_or_default` (`:114`), `Result.is_ok_and` (`:153`), `Result.is_err` (`:163`), `AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get` (`AspisX1/FunsExternal.lean:205`), and the separate `AspisX1` pubkey externals `AspisX1.solana_pubkey.Pubkey.{to_bytes, new_from_array, create_program_address}` (`AspisX1/FunsExternal.lean:168,186,196`, already isolated in `AspisBlitzRustNV5Consistent.lean` as `PubkeyRealSpec` and `PdaRealSpec`).

3. **Obstruction 3 (Existence-only completeness rows admit counter-models failing functional Pool checks)**:
   - `row25_constant_pda_collides`: Row 25 (`X2PubkeyFindProgramAddressCompletenessFor`) is satisfied by `fun _ _ => .ok (pk0, 255#u8)`, collapsing all PDA derivations (`master = lane_0`) and failing `require_unique_accounts`.
   - `row17_false_and_row27_empty_copy_fail_zeroed_copy`: `rentExFn := fun _ _ _ => .ok false` satisfies Row 17 and `invSignFn` returning a 0-byte System-owned copy satisfies Row 27, yet every returned copy fails `require_program_owned_zeroed_copy_v1` (`0 ≠ 384`, `is_exempt ≠ .ok true`).
   - `row26_empty_return_has_wrong_len`: `invRetFn` returning `Vec.new U8` (0 bytes) satisfies repaired Row 26 while failing the 792-byte verifier return check (`0 ≠ 792`). Adopted `CpiReturnDataAttributionRow` cannot supply the 792 bytes non-circularly because `theoremA5` and `theoremB6_inMemory` only apply it after `processTraceAt7S solanaSpec` has already returned `.ok (.Ok (), log)`.

4. **Obstruction 4 (`stepTx` B9-3 decoupling across oracles and `SolanaDigest` vs `dig H0`)**:
   - `stepTx_terminal_solanaSpec_cannot_agree_across_two_oracles`: `E2EHarvestCampaignTrace.stepTx` (`E2EHarvestCampaignTrace.lean:156-160`) hardcodes `committed := terminalCallSucceeded pool c ((ShaCall.terminal c).run dc lc H)` on `"ASQ8"` calls (varying with `H`), whereas `AgaveExecutesPoolEntrypointRow` evaluates `processAt7` = `solanaSpec` (which takes no `H`). For any fixed terminal call `c` whose verdict differs between two oracles `H1` and `H2`, no `H`-independent `env` can satisfy `committed = true ↔ ∃ log, processTraceAt7S solanaSpec ... = .ok (.Ok (), log)` at both `H1` and `H2`.
   - Furthermore, `CpiReturnDataAttributionRow` (`E2EHarvestProposedRuntimeRows.lean:472`) invokes `AspisX1.process_r1_cost_probe_instruction` with opaque `SolanaDigest`, not `dig H0`, and `E2ECompletenessExists.lean:146` leaves open the fixed point uniting `EmittedCallPublished` with `DigestAgree ProverAspis.HostSha256 (dig H0)` required by `theoremB6_inMemory`.

### 18.4 Genuinely Derivable V10 Witness Components (`proofs/end-to-end/E2EWitnessV10Components.lean`)

With zero assumed execution hypotheses (`hInitExec`, `hDepExec`, `hWdrExec`, `hWdrCommitH0`, `hDblFail`, `hUnearned`), `E2EWitnessV10Components.lean` proves:

- **Requirement 1 (`AS8C` checkpoint history & 6-round pre-genesis rent)**: `six_round_magics_distinct_and_nonTerminal` proves `AS8I`, `AS8D`, `AS8C` (`[65, 83, 56, 67]`), and `ASQ8` are pairwise distinct and none of the first three carries terminal magic; `s0_preGenesis_v10_clean_and_six_round_rent` proves `PreInitClean` and `111,805,440 + 6 × 5,000 = 111,835,440 ≤ 1,000,000,000` lamports; `ckptHistory_after_AS8C_contains_anchor` proves appending `ckpt0` after `AS8C` moves the checkpoint history from `[]` to `[ckpt0]` with `ckpt0 ∈ [ckpt0]`.
- **Requirement 2 (B9-3 `stepTx` agreement)**: `stepTx_nonTerminal_agrees_with_solanaSpec_and_agave` proves unconditionally that every non-terminal Pool round (`AS8I`, `AS8D`, `AS8C`) run through `stepTx pool (solanaSpecExecRunner ...)` commits if and only if `processTraceAt7S solanaSpec` succeeds and satisfies `AgaveExecutesPoolEntrypointRow` by proof. `stepTx_terminal_agrees_with_solanaSpec_and_agave` proves the matching agreement and `AgaveExecutesPoolEntrypointRow` derivation on terminal rounds (`ASQ8`) whenever `terminalCallSucceeded` at `H0` agrees with `processTraceAt7S solanaSpec`.
- **Requirement 4 (`H0` in `campaignMass` support)**: `H0_in_campaignMass_support` proves `extendWith S (fun q => H0 q.val) H0 = H0` and `0 < campaignMass S H0 (fun H _ => H = H0)` for every finite query domain `S : Finset Bytes` (defeating Probe A2 without any oracle-support assumption).
- **Derived occupied-marker double-spend rejection (B9-6)**: `occupied_marker_classify_never_ok` and `occupied_marker_recheck_never_ok` derive directly from `AspisX2.nullifier.classify_nullifier_marker_account_v1` (`AspisX2/Funs.lean:14556-14623`), adopted `PoolBorrowCarried`, and adopted `poolPubkeyEq` that any Pool-owned marker account whose carried bytes are non-zero (`len ≠ 208` or `page_bytes_are_zero = .ok false`) never returns `.ok (.Ok prep)` regardless of oracle `H`.
- **Requirement 5 (Forged proof passing `parse_packed_shape` and `canonical_scan`, rejected cryptographically)**: `forged_proof_passes_parse_and_scan_rejected_cryptographically` exhibits the concrete 55,815-byte proof `forgedProof := nvProofSlice nvData n0 n1 n2` and oracle `H_bad := fun _ => distinctState (committedRoot parsed 0)` such that `parse_packed_shape forgedProof = .ok (.Ok ())`, `canonical_scan forgedProof = .ok (.Ok ())`, and `verify_unobserved (dig H_bad) (nvEmittedPub nvData) forgedProof () ≠ .ok (.Ok ())` (proved via `AspisBlitzRustAlloc.parseSummed_source_cut_alloc`, `AspisRefine.Join.authentication_join`, `AspisOneTx.inPlaceB_success`, and `runLevels_succ_const_oracle`, defeating Probe E1).

### 18.5 Probe Rerun (`proofs/end-to-end/audit/AuditB10Probes.lean`) and Headline Axiom Audit

`audit/AuditB10Probes.lean` reruns the B6, B7, B8, and B9 probe suite against `CompletenessRows20261218` and the V10 components:

| Probe | Target in V9 | Status in V10 (`AuditB10Probes`) |
|---|---|---|
| C1a (empty System ix + `100 × 100` oversized seeds) | Violated by V9 Row 27 | **FIXED** (`probes_c1_c2_c3_defeated_by_v10`: rejected by Row 27 & Row 29) |
| C1b (empty System ix + aliasing indices `0 = 0`) | Violated by V9 Row 28 | **FIXED** (`probes_c1_c2_c3_defeated_by_v10`: rejected by Row 28) |
| C2 (empty `ix.accounts` + missing refutability) | Violated by V9 Row 26 | **FIXED** (`probes_c1_c2_c3_defeated_by_v10`, `row26_v10_consistent_and_refutable`) |
| C3 (NUL byte `0#u8` in `from_utf8`) | Violated by V9 Row 23 | **FIXED** (`probes_c1_c2_c3_defeated_by_v10`: `¬ isLowerHexByte 0#u8`) |
| C4 (constant `derefFn`/`lamFn` incompatible with carried rows) | Violated by V9 consistency proof | **FIXED** (`completeness_rows_20261218_jointly_consistent_with_adopted_rows`, `completeness_rows_20261218_concrete_carrier_model_sat`) |
| A2 (`H0` outside `campaignMass` support) | Violated by V9 free `g` | **FIXED** (`rerun_b6_b7_b8_b9_probes_v10`: `0 < campaignMass S H0 (fun H _ => H = H0)`) |
| E1 (byte-0 parse-only forged proof rejection) | Violated by V9 `forgedProof` | **FIXED** (`rerun_b6_b7_b8_b9_probes_v10`: passes `parse_packed_shape` + `canonical_scan`, rejected cryptographically) |
| B9-1 (`AS8C` missing -> `[] ≠ [anchor]`) | Vacuous V9 `theoremA5`/`theoremB6` | **FIXED** at history level (`ckptHistory_after_AS8C_contains_anchor`); full zero-hypothesis execution **BLOCKED** by Obstructions 1 to 4 |
| B9-6 (`hDblFail` assumed double-spend rejection) | Assumed in V9 | **FIXED** at marker level (`occupied_marker_classify_never_ok`) |
| B6/B7/B8 invariants (`PreInitClean`, mainnet rent, OOM-46, Agave-20001, 16 KDF points) | Green in V9 | **GREEN** (`rerun_b6_b7_b8_b9_probes_v10`, `completeness_rows_20261218_jointly_consistent_with_adopted_rows`) |
| Headline `#print axioms` (`theoremA5`, `theoremB6_unified`, `theoremB6_inMemory`) | 0 completeness rows, 0 forbidden | **GREEN** (`audit/AuditB10Probes.lean`: 0 completeness rows, 0 `sorryAx`, 0 `ofReduceBool`, 0 `SameHashBytes`, 0 `ClaimsBoxOK`) |

### 18.6 Compile Receipts (18 December 2026, Single-File Builds, Capped `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-j3 -M7000`, `swaps=0`)

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | SHA-256 (prefix 16) | `#print axioms` audit |
|---|---:|---:|---:|---:|---|---|
| `E2ECompletenessRowsV10` | 0 | 2.96 | 5,323,184 | 0 | `a8df99ea9ed4ed83` | All 7 theorems (`row11_v10_consistent_and_refutable`, `row23_v10_consistent_refutable_and_rejects_nul`, `row26_v10_consistent_and_refutable`, `row26_v10_concrete_refutable_of_accepting_call`, `rows27_to_29_v10_consistent_and_refutable`, `completeness_rows_20261218_jointly_consistent_with_adopted_rows`, `completeness_rows_20261218_concrete_carrier_model_sat`): standard Lean axioms + frozen externals only (`concrete_carrier_model_sat`: `[propext, choice, Quot.sound]` only); 0 `sorryAx`, 0 `ofReduceBool` |
| `E2EWitnessV10Obstruction` | 0 | 3.38 | 5,285,196 | 0 | `4e28e90cd766f73a` | All 12 obstruction theorems: standard Lean axioms + frozen externals only; 0 `sorryAx`, 0 `ofReduceBool` |
| `E2EWitnessV10Components` | 0 | 4.72 | 6,873,964 | 0 | `e1658134ebe2c80e` | All 9 component theorems (`six_round_magics_distinct_and_nonTerminal`, `s0_preGenesis_v10_clean_and_six_round_rent`, `ckptHistory_after_AS8C_contains_anchor`, `stepTx_nonTerminal_agrees_with_solanaSpec_and_agave`, `stepTx_terminal_agrees_with_solanaSpec_and_agave`, `H0_in_campaignMass_support`, `occupied_marker_classify_never_ok`, `occupied_marker_recheck_never_ok`, `forged_proof_passes_parse_and_scan_rejected_cryptographically`): standard Lean axioms + frozen externals only; 0 `sorryAx`, 0 `ofReduceBool` |
| `audit/AuditB10Probes` | 0 | 4.02 | 6,847,120 | 0 | `f97df96fee0b7b3e` | `probes_c1_c2_c3_defeated_by_v10`, `rerun_b6_b7_b8_b9_probes_v10`, and headline checks on `theoremA5`, `theoremB6_unified`, `theoremB6_inMemory`: 0 completeness rows, 0 `sorryAx`, 0 `ofReduceBool`, 0 `SameHashBytes`, 0 `ClaimsBoxOK` |

### 18.7 Remaining Blockers for a Zero-Hypothesis Concrete Payout Witness

Unblocking a zero-hypothesis concrete payout witness for `theoremA5` and `theoremB6_inMemory` under the HARD ACCEPTANCE RULE requires an explicit owner decision on four architectural prerequisites (none of which can be discharged by bounded existence-only completeness rows alone):

1. **Concrete or inhabited opaque carrier types (`Obstruction 1`)**: instantiating `AspisX2.alloc.rc.Rc`, `AspisX2.core.cell.RefCell`, `AspisX2.core.cell.Ref`, `AspisX2.solana_rent.Rent`, `AspisX1.alloc.rc.Rc`, and `AspisX1.core.cell.RefCell` (or adopting explicit witness-only carrier constructors/injections in `TypesExternal` models) so distinct `AccountInfo` cells can be exhibited without free parameters.
2. **Functional witness-only specifications for the remaining opaque externals (`Obstructions 2 and 3`)**: covering `Rent.get`, `Clock.get`, `data_is_empty` (forward empty -> `true` direction), `Slice.ne`, `chunks`/`Chunks.next`, `Array.each_ref`/`map`, `Option.unwrap_or_default`, `Result.is_ok_and`/`is_err`, `AspisX1.Pubkey.{new_from_array, to_bytes, create_program_address}`, and the functional post-conditions of `find_program_address` (distinct PDAs), `Rent.is_exempt` (`true` on rent-exempt lamports), `invoke_signed_copy_owner_and_account_v1` (zeroed Pool-owned copy of exact length), and `invoke_for_return_data_v1` (792-byte matching `ResultBytes`).
3. **`stepTx` and `SolanaDigest` alignment at `H0` (`Obstruction 4`)**: resolving how `stepTx`'s oracle-dependent `terminalCallSucceeded` (which varies over all `H` in `theoremA5`) is meant to align with `H`-independent `processTraceAt7S solanaSpec` and `SolanaDigest` inside `CpiReturnDataAttributionRow`.
4. **Prover-to-verifier fixed point for `theoremB6_inMemory`**: discharging `EmittedCallPublished ∧ DigestAgree ProverAspis.HostSha256 (dig H0)` (`E2ECompletenessExists.lean:146`) or scoping the `theoremB6_inMemory` non-vacuity target to a single fixed oracle `H0` matching the prover's SHA-256 instance.


---

## 19. Conditional End-to-End Non-Vacuity Under `ValidWithdrawalExecutes` (18 December 2026)

By binding owner decision of 18 December 2026, work on a fully derived zero-hypothesis payout witness stopped following the Section 18 obstruction analysis. End-to-end non-vacuity for `theoremA5` and `theoremB6_inMemory` (and hence `theoremB6_unified`) is now closed with **zero new completeness rows** and **one** named concrete execution hypothesis, `ValidWithdrawalExecutes`. No headline soundness file (`E2ETheoremA5.lean`, `E2ETheoremB6.lean`, or any soundness dependency) was modified; base revision `1ce934adfde` on branch `e2e-conditional` against the frozen HVZK release pin (`1b85fbcc301`).

### 19.1 Exact Statement of `ValidWithdrawalExecutes` (`proofs/end-to-end/E2EValidWithdrawalExecutes.lean`)

`ValidWithdrawalExecutes` is a Lean `Prop` (never a Lean `axiom`), defined in its own dedicated module (`AspisE2E.ValidWithdrawal.ValidWithdrawalExecutes`) as the instantiation of `ValidWithdrawalExecutesFor` at the frozen Pool execution functions `processTraceAt7S solanaSpec`, `terminalCallSucceeded`, `IsNativeVaultWithdrawal9`, and `committedNullifiersForMaster`, with `ks := mkPreGenesisKeys7 pool token system rows.bytesRow`.

Its statement covers **one concrete 4-step history** `[cInit ("AS8I"), cDep ("AS8D"), cCkpt ("AS8C"), cWdr ("ASQ8")]` starting from the pre-genesis state `deployState := s0_preGenesis_v9 ks` at **one fixed oracle `H0`** in the support of `campaignMass`, using the `H0`-parameterised environment `rootEnv H0 = rootEnvOf6 (envOf H0)`:

1. `rootEnv H0 = rootEnvOf6 (envOf H0)` and `∀ S : Finset Bytes, 0 < campaignMass S H0 (fun H _ => H = H0)`.
2. Round 0 (`cInit`, magic `"AS8I"`, `cInit.pool = ks.pool`, `cInit.accounts[0].key = ks.master`) succeeds under `processTraceAt7S solanaSpec (envOf H0 cInit.data)`.
3. Round 1 (`cDep`, magic `"AS8D"`, `cDep.pool = ks.pool`) succeeds under `processTraceAt7S solanaSpec (envOf H0 cDep.data)`.
4. Round 2 (`cCkpt`, magic `"AS8C"`, `cCkpt.pool = ks.pool`) succeeds under `processTraceAt7S solanaSpec (envOf H0 cCkpt.data)`.
5. Round 3 (`cWdr`, terminal magic `"ASQ8"`, `cWdr.pool = ks.pool`, `cWdr.accounts[0].key = ks.master`, `IsNativeVaultWithdrawal9 ks.pool ks.vault cWdr`) succeeds under `processTraceAt7S solanaSpec (envOf H0 cWdr.data)`, commits at `H0` (`terminalCallSucceeded ks.pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true`), strictly debits `ks.vault` (`∃ amt, 0 < amt ∧ (postWdr ks.vault).copied_lamports.val + amt = (step2.2 ks.vault).copied_lamports.val`), and records its nullifier `nWdr ∈ committedNullifiersForMaster ks.pool ks.master [step0.1, step1.1, step2.1, txWdr]`.

`ValidWithdrawalExecutes` makes no universal claim over all oracles `H`, mentions no soundness event (`TheoremA3Bad`, `Bad`, `Nodup`, `PathLedger`, or `poolTheftWin`), and consumes zero completeness rows. Empirical evidence supporting this concrete transaction execution is recorded in `docs/v2-128/DEVNET.md` on branch `128-bit` (40/40 signed LiteSVM `w24_lifecycle_negative`, 48/48 `f5h_negative`, local Agave 4.4.2 8/8 matrix payments with 12/12 rejections, and the 14 December 2026 live Solana devnet 8/8 matrix payments and 12/12 rejections) and in the HVZK release devnet records (`build/proofs/devnet-hvzk-20261210/DEVNET-HVZK.md`).

### 19.2 Separation of Unconditionally Lean-Checked Results and Conditional Results

The unconditional non-vacuity results proved in Lean with zero `ValidWithdrawalExecutes` hypothesis and zero completeness rows are kept separate from the payout-dependent theorems:

| Status | Theorem and module | Exact scope |
|---|---|---|
| **PROVED unconditionally** (zero `ValidWithdrawalExecutes`, zero completeness rows) | `unconditional_nonvacuity_init_deposit_ckpt_and_rejections` (`E2EConditionalDoubleSpend.lean`), `s0_preGenesis_v10_clean_and_six_round_rent`, `six_round_magics_distinct_and_nonTerminal`, `ckptHistory_after_AS8C_contains_anchor`, `stepTx_nonTerminal_agrees_with_solanaSpec_and_agave`, `occupied_marker_classify_never_ok`, `occupied_marker_recheck_never_ok` (`E2EWitnessV10Components.lean`), `H0_in_campaignMass_support_cond`, `rejectedCallCond_never_solanaSpec`, `solanaSpecExecRunner_ckpt_commits`, `nonTerminal_step_preserves_vault_init_of_feePayer` (`E2EValidWithdrawalExecutes.lean`) | Pre-genesis `PreInitClean` (`¬ PoolTreeStateInv`) and mainnet 6-round rent coverage (`111,805,440 + 30,000 ≤ 1,000,000,000`); pairwise-distinct non-terminal `AS8I`/`AS8D`/`AS8C` magics; post-`AS8C` checkpoint history `[ckpt0]` containing `ckpt0`; `stepTx` agreement with `processTraceAt7S solanaSpec` and `AgaveExecutesPoolEntrypointRow` on init, deposit (`2 ≤ logDep.length`), and checkpoint; unconditional rollback of `rejectedCallCond` across all environments and oracles; unconditional rejection of any occupied Pool-owned marker (length `≠ 208` or non-zero 208-byte marker) by `classify_nullifier_marker_account_v1` and `recheck_pair_forest_nullifier_marker_v1`; `0 < campaignMass S H0 (fun H _ => H = H0)` for every finite `S`. |
| **PROVED unconditionally** (consistency & refutability of `ValidWithdrawalExecutes`) | `validWithdrawalExecutes_concrete_model_sat`, `validWithdrawalExecutes_consistent_with_adopted_rows`, `validWithdrawalExecutes_refutable` (`E2EValidWithdrawalExecutes.lean`), `probe_consistency_blocks_false` (`audit/AuditConditionalProbes.lean`) | Joint model exhibiting an interpretation of the opaque externals in which `ValidWithdrawalExecutesFor` holds simultaneously with every adopted runtime row used by A5/B6 (including `PoolBorrowCarried` and `PoolLamportsCarried`, strict vault debit `5,890,880 → 4,890,880`, and recorded nullifier `null0`). The concrete zero-parameter witness `validWithdrawalExecutes_concrete_model_sat` depends only on `[propext, choice, Quot.sound]`. `validWithdrawalExecutes_refutable` proves the hypothesis is not tautologically true. |
| **PROVED conditionally on `ValidWithdrawalExecutes`** (zero completeness rows, zero `hDblFail`, zero `hUnearned`, zero `hPayerPres`) | `nonvacuity_theoremA5_conditional` (`E2ETheoremA5ConditionalNonVacuity.lean`) | Instantiates every hypothesis of `theoremA5` on the 6-round history (`nPre = 3`, `nCamp = 3`, `k = 6`, `g := H0`, `realisticOwnQ9 = 28,424,750`, `realisticA5QCond = 28,434,272`) using `ValidWithdrawalExecutes` plus A5's own adopted runtime/SDK/crypto rows (`ContractAny`, `ContractReserve`, `borrow`, `deref`, `rows`, `PoolBorrowCarried`, `AdoptedTxRows`, `PreprocessFeePayerOwnerRow`, `CpiReturnDataAttributionRow`, `SignedCopyCpiReadbackRow32`, `SourceStart`'s `boxFromVec` and `hInitBody`, and `Bounded.CollisionBound`). `AgaveExecutesPoolEntrypointRow` is proved across all 6 rounds and all `H`. At `H0`: `AS8I`, `AS8D` (`2 ≤ logDep.length`), `AS8C`, and native-SOL `ASQ8` commit (`4 ≤ logWdr.length`, `verifierRecords ≠ []`), strictly debiting `ks.vault` (`0 < wplan.amount.val`) and recording `nWdr`; derived occupied-marker `cDbl` (`occupied_double_spend_from_withdrawal`, reusing V10 `occupied_marker_classify_never_ok` and `occupied_marker_recheck_never_ok`) loads the identical `inputsWdr`/`nWdr` and is rejected across all `H` and under `processTraceAt7S solanaSpec`; `cRej` rolls back; concrete 55,815-byte `forgedProof` (`forged_proof_rejected_cryptographically_of_withdrawal`, reusing V10 `forged_proof_passes_parse_and_scan_rejected_cryptographically` with `VerifierSevenAllocsOK` derived from `ValidWithdrawalExecutes`) passes `parse_packed_shape` and `canonical_scan` and fails cryptographically in `verify_unobserved (dig H_bad)`; and full `theoremA5` conclusions (`Reached.PathLedger`, `.Nodup`, native vault solvency, sharp F1 bound) hold. |
| **PROVED conditionally on `ValidWithdrawalExecutes`** (zero completeness rows, zero `hDblFail`, zero `hUnearned`, zero `hPayerPres`) | `nonvacuity_theoremB6_conditional` (`E2ETheoremB6ConditionalNonVacuity.lean`) | Instantiates every hypothesis of `theoremB6_inMemory` (and `theoremB6_unified`) on the 6-round unified campaign (`nPre = 3`, `nCamp = 3`, `b.submissions = 6`, `b.calls = 1`, `b.work = realisticB6Work9 = 2^25`, `outside := H0`, 1 honest wallet call `req0`, `realisticOwnQ9 = 28,424,750` SHA queries, 16 distinct KDF points `attKdfPoint9 15..0`, `Phi_real := Phi_ideal` at `ε = 0`) using `ValidWithdrawalExecutes` plus B6's own adopted runtime/prover/crypto rows. On `cInit`, `cDep`, `cCkpt`, and `cRej`, `ProgReadsBounded 0` is proved; on the two loading `ASQ8` calls `cWdr` and `cDbl`, `ProgReadsBounded 1587` is carried directly as a sub-part of `theoremB6_inMemory`'s own `hC : OwnInClass` premise (frozen `E2EPortHNightCanonicalCall.loadedProgram` uses `Classical.choose` on `Realizes`, see `AuditB7Indep`). Delivers the same concrete `H0` payout, derived occupied-marker double-spend rejection, unconditional rejection, concrete 55,815-byte cryptographic forgery rejection, `Reached.PathLedger`, `.Nodup`, native vault solvency, `b5ExactBound`, and `b5D4Bound`. |

### 19.3 Consistency Proof and AuditB6 to B9 Probe Results (`proofs/end-to-end/audit/AuditConditionalProbes.lean`)

Attempting to derive `False` from `ValidWithdrawalExecutes` and the conditional witnesses using the full AuditB6 to AuditB9 probe battery yields the following outcomes:

| Probe | Target | Outcome on Conditional Suite |
|---|---|---|
| Joint consistency & Probe C4 | Adopted runtime rows + `PoolBorrowCarried` + `PoolLamportsCarried` | **Blocked (`False` cannot be derived)** — `validWithdrawalExecutes_concrete_model_sat` (`[propext, choice, Quot.sound]` only) and `validWithdrawalExecutes_consistent_with_adopted_rows` construct a faithful joint model with strict vault debit `5,890,880 → 4,890,880` and recorded nullifier `null0`. `validWithdrawalExecutes_refutable` proves non-triviality. |
| AuditB9-1 (`[] ≠ [anchor]` vacuity) | Pre-genesis `AS8I → AS8D` empty checkpoint history | **Blocked (`False` cannot be derived)** — `ValidWithdrawalExecutes` includes Round 2 `AS8C` (`magicAS8C_cond`), advancing checkpoint history `[] → [ckpt0]` with `ckpt0 ∈ [ckpt0]` prior to `ASQ8` (`probe_auditB6_to_B9_battery_conditional`). |
| AuditB9-2 / Probe A2 (`H0` outside `campaignMass` support) | Free fallback oracle `g` | **Blocked** — `g := H0` (A5) and `outside := H0` (B6) are fixed inside the theorems, proving `0 < campaignMass S H0 (fun H _ => H = H0)` for every finite `S`. |
| AuditB9-3 (`rootEnv` and `AgaveExecutesPoolEntrypointRow`) | Decoupled fallback runner | **Blocked on all 6 witness rounds** — `rootEnv H0 = rootEnvOf6 (envOf H0)`, zero oracle-trace fallback, and `AgaveExecutesPoolEntrypointRow` is proved across all 6 rounds and all oracles `H`. (The frozen `stepTx` signature remains `H`-independent as documented in Section 18.3 Obstruction 4; `cInit`, `cDep`, `cCkpt`, `cRej` are non-terminal, `cDbl` fails for all `H`, and `cWdr` commits at `H0` and rolls back when `terminalCallSucceeded = false`.) |
| AuditB9-4 / Probes C1a, C1b, C2, C3 | Over-broad completeness rows | **Inapplicable** — zero completeness rows appear anywhere in `ValidWithdrawalExecutes`, `nonvacuity_theoremA5_conditional`, or `nonvacuity_theoremB6_conditional`. |
| AuditB9-5 / Probe E1 | Parse-only rejection of forged proof | **Defeated** — `forged_proof_rejected_cryptographically_of_withdrawal` derives `VerifierSevenAllocsOK` from `ValidWithdrawalExecutes` + `ContractAny` + `ContractReserve` and invokes V10's `forged_proof_passes_parse_and_scan_rejected_cryptographically` to produce a 55,815-byte proof passing `parse_packed_shape` and `canonical_scan` before cryptographic rejection in `verify_unobserved (dig H_bad)`. |
| AuditB9-6 / Probe F1 | Assumed double-spend rejection (`hDblFail`) | **Defeated** — `occupied_double_spend_from_withdrawal` constructs `cDbl` directly from `cWdr` (replacing only `accounts[layoutWdr.marker_index]` with a Pool-owned 192-byte occupied account) and derives `∀ H, terminalCallSucceeded pool cDbl ... = false` and `∀ env log, processTraceAt7S solanaSpec ... ≠ .ok (.Ok (), log)` using V10's `occupied_marker_classify_never_ok` and `occupied_marker_recheck_never_ok`. |
| AuditB6 to B8 invariants | `PreInitClean`, 6-round mainnet rent, rollback, 16 KDF points, strict query bounds, single-oracle `H0` | **All green** (`probe_auditB6_to_B9_battery_conditional`, `witnessUadvCond_strict_query_lower_bounds`). |

### 19.4 Compile Receipts and Headline `#print axioms` Audit (18 December 2026)

Every module was compiled singly with `lake env lean -j3 -M7000` inside a dedicated cgroup scope (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `swaps=0`) against the pinned objects of base revision `1ce934adfde`.

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | SHA-256 (prefix 16) | `#print axioms` summary |
|---|---:|---:|---:|---:|---|---|
| `E2EValidWithdrawalExecutes` | 0 | 4.79 | 6,931,304 | 0 | `be406e4fb2c07102` | `H0_in_campaignMass_support_cond` and `validWithdrawalExecutes_concrete_model_sat`: `[propext, choice, Quot.sound]` only (3 axioms); `validWithdrawalExecutes_consistent_with_adopted_rows` (67) and `validWithdrawalExecutes_refutable` (66): standard Lean axioms + frozen externals only; 0 `sorryAx`, 0 `ofReduceBool` |
| `E2EConditionalLayoutBridge` | 0 | 4.16 | 4,931,240 | 0 | `e9c1158ffe3f2d4b` | `load_terminal_inputs_v1_congr`, `load_terminal_inputs_v1_checkpoint_len_192`, `spend_layout_marker_index_det`, `terminalWithDigest_ok_implies_inputs_layout_marker_classify`: standard Lean axioms + frozen externals only; 0 `sorryAx`, 0 `ofReduceBool` |
| `E2EConditionalForgery` | 0 | 3.59 | 6,222,004 | 0 | `6e767a4084307a28` | `forged_proof_rejected_cryptographically_of_withdrawal`: standard Lean axioms + frozen externals only; 0 `sorryAx`, 0 `ofReduceBool` |
| `E2EConditionalDoubleSpend` | 0 | 3.73 | 6,246,044 | 0 | `3bd04bc70302f218` | `occupied_double_spend_from_withdrawal`, `unconditional_nonvacuity_init_deposit_ckpt_and_rejections` (62): standard Lean axioms + frozen externals only; 0 `sorryAx`, 0 `ofReduceBool` |
| `E2ETheoremA5ConditionalNonVacuity` | 0 | 5.35 | 6,302,888 | 0 | `d009a31e146751da` | `sixRoundSelectCond_frames`, `sixRoundSelectCond_budgets`, `nonvacuity_theoremA5_conditional` (89), `theoremA5` (89): 0 completeness rows, 0 `ValidWithdrawalExecutes`, 0 `sorryAx`, 0 `ofReduceBool` |
| `E2ETheoremB6ConditionalNonVacuity` | 0 | 8.66 | 6,411,884 | 0 | `06bfeecc827e75a3` | `witnessUadvCond_strict_query_lower_bounds`, `driver_sixRoundCond_visible`, `nonvacuity_theoremB6_conditional` (114), `theoremB6_inMemory` (114), `theoremB6_unified` (114): 0 completeness rows, 0 `ValidWithdrawalExecutes`, 0 `sorryAx`, 0 `ofReduceBool` |
| `audit/AuditConditionalProbes` | 0 | 3.89 | 6,248,416 | 0 | `f3556a1664bf4112` | `probe_consistency_blocks_false` (3 axioms: `[propext, choice, Quot.sound]`), `probe_auditB6_to_B9_battery_conditional` (80), plus headline `#print axioms` audit below |

**Headline soundness `#print axioms` audit (`audit/AuditConditionalProbes.lean`)**:

- `AspisE2E.TheoremA.theoremA5`: 89 axioms (`propext`, `choice`, `Quot.sound`, and 86 frozen Aeneas/Rust opaque externals). Zero completeness rows, zero `ValidWithdrawalExecutes`, zero `sorryAx`, zero `ofReduceBool`, zero `SameHashBytes`, zero `ClaimsBoxOK`.
- `AspisE2E.TheoremB6.theoremB6_unified`: 114 axioms (`propext`, `choice`, `Quot.sound`, and 111 frozen Aeneas/Rust opaque externals). Zero completeness rows, zero `ValidWithdrawalExecutes`, zero `sorryAx`, zero `ofReduceBool`, zero `SameHashBytes`, zero `ClaimsBoxOK`.
- `AspisE2E.TheoremB6.theoremB6_inMemory`: 114 axioms (identical closure to `theoremB6_unified`). Zero completeness rows, zero `ValidWithdrawalExecutes`, zero `sorryAx`, zero `ofReduceBool`, zero `SameHashBytes`, zero `ClaimsBoxOK`.


---

## 20. Audit B10 Repairs to Conditional End-to-End Non-Vacuity (18 December 2026)

Independent audit B10 (`docs/end-to-end/AUDIT-B10.md` and `proofs/end-to-end/audit/AuditB10Indep.lean`) identified five concrete defects in the Section 19 conditional non-vacuity files (`B10-1` through `B10-5`). On branch `e2e-conditional2` (branched from `e2e-sound` at `6ce5db2dd1e` against the frozen HVZK release pin `1b85fbcc301`), all five defects have been repaired across the conditional non-vacuity modules without modifying any headline soundness file (`E2ETheoremA5.lean`, `E2ETheoremB6.lean`, or any soundness dependency) and without introducing any completeness row or new Lean axiom.

### 20.1 Verbatim Statement of the Repaired `ValidWithdrawalExecutes` (`proofs/end-to-end/E2EValidWithdrawalExecutes.lean`)

`ValidWithdrawalExecutes` is a Lean `Prop` (never a Lean `axiom`) scoped exclusively to one concrete 4-step history `[cInit ("AS8I"), cDep ("AS8D"), cCkpt ("AS8C"), cWdr ("ASQ8")]` starting from the realistic pre-initialisation deploy state `s0_withVerifierInfra ks infra` at one fixed oracle `H0`. Unused conjuncts from Section 19 (`rootEnv`, `campaignMass`, and duplicate debit/nullifier clauses) have been removed so that strict vault debit, recorded nullifier, occupied 208-byte double-spend rejection, and real-round cryptographic forgery rejection are all derived rather than assumed.

```lean
def ValidWithdrawalExecutes
    (dc : DataCells) (lc : LamportCells)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (infra : VerifierInfraDeploy (mkPreGenesisKeys7 pool token system rows.bytesRow))
    (envOf : (Bytes → State) → Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (H0 : Bytes → State)
    (cInit cDep cCkpt cWdr : TerminalCall Unit) : Prop :=
  let ks := mkPreGenesisKeys7 pool token system rows.bytesRow
  let deployState := s0_withVerifierInfra ks infra
  let runner := solanaSpecExecRunner pool ks.payer rows.unsigned rows.signed rows.verifier
    rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf
  -- 1. Round 0 (`AS8I` pool initialization on `pool` / `ks.master`): executes with `envOf H0`.
  cInit.pool = pool ∧
  cInit.data.val.take 4 = magicAS8I_cond ∧
  (∃ mInitAcc, Slice.index_usize cInit.accounts 0#usize = .ok mInitAcc ∧ mInitAcc.key = ks.master) ∧
  (∃ logInit, processTraceAt7S solanaSpec (envOf H0 cInit.data) pool cInit.accounts cInit.data [] = .ok (.Ok (), logInit)) ∧
  -- 2. Round 1 (`AS8D` deposit on `pool`): executes with `envOf H0`.
  cDep.pool = pool ∧
  cDep.data.val.take 4 = magicAS8D_cond ∧
  (∃ logDep, processTraceAt7S solanaSpec (envOf H0 cDep.data) pool cDep.accounts cDep.data [] = .ok (.Ok (), logDep)) ∧
  -- 3. Round 2 (`AS8C` checkpoint creation on `pool`): executes with `envOf H0`.
  cCkpt.pool = pool ∧
  cCkpt.data.val.take 4 = magicAS8C_cond ∧
  (∃ logCkpt, processTraceAt7S solanaSpec (envOf H0 cCkpt.data) pool cCkpt.accounts cCkpt.data [] = .ok (.Ok (), logCkpt)) ∧
  -- 4. Round 3 (valid native-SOL `ASQ8` withdrawal at the ONE fixed oracle `H0`):
  cWdr.pool = pool ∧
  hasTerminalMagic cWdr.data ∧
  (∃ mWdrAcc, Slice.index_usize cWdr.accounts 0#usize = .ok mWdrAcc ∧ mWdrAcc.key = ks.master) ∧
  IsNativeVaultWithdrawal9 pool ks.vault cWdr ∧
  (∃ logWdr, processTraceAt7S solanaSpec (envOf H0 cWdr.data) pool cWdr.accounts cWdr.data [] = .ok (.Ok (), logWdr)) ∧
  terminalCallSucceeded pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true ∧
  -- State evolution from `deployState := s0_withVerifierInfra ks infra` through Rounds 0–3:
  (let step0 := stepTx pool runner deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H0, []⟩
   let step1 := stepTx pool runner step0.2 ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H0, []⟩
   let step2 := stepTx pool runner step1.2 ⟨.terminal cCkpt, (ShaCall.terminal cCkpt).run dc lc H0, []⟩
   let step3 := stepTx pool runner step2.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H0, []⟩
   step0.1.1.committed = true ∧ step1.1.1.committed = true ∧
   step2.1.1.committed = true ∧ step3.1.1.committed = true)
```

Empirical evidence that this concrete withdrawal history executes in the real system is the signed LiteSVM and live Solana devnet payout record in `docs/v2-128/DEVNET.md` (branch `128-bit`: 40/40 LiteSVM `w24_lifecycle_negative`, 48/48 `f5h_negative`, local Agave 4.4.2 8/8 matrix payments with 12/12 rejections, and 14 December 2026 live devnet 8/8 matrix payments with 12/12 rejections) and `build/proofs/devnet-hvzk-20261210/DEVNET-HVZK.md`.

### 20.2 Audit B10 Disposition and Boundary Between Derived Results and `ValidWithdrawalExecutes`

Every finding in `docs/end-to-end/AUDIT-B10.md` is accounted for in the repaired modules:

| Audit ID | Defect in Section 19 | Repair in `e2e-conditional2` | Status |
|---|---|---|---|
| **B10-1** | Misleading stub-executor (`ValidWithdrawalExecutesFor`), local-struct (`validWithdrawalExecutes_concrete_model_sat`), and tautological (`probe_consistency_blocks_false`) consistency theorems | All three removed completely. Lean consistency of the real opaque-Aeneas `ValidWithdrawalExecutes` is not claimed; empirical devnet/LiteSVM payouts are the evidence, and `validWithdrawalExecutes_refutable` proves the real hypothesis is refutable on malformed calls. | **REPAIRED (proved)** |
| **B10-2** | `s0_preGenesis_v9` set every account to 0 bytes, contradicting `authenticate_asq8_accounts` + `AdoptedTxRows` (`EntryData`) whenever `AS8I → AS8D → AS8C` stays within Pool-only sizes `{0, 192, 384, 768, 8256}` (Probe A2 derived `False`) | Replaced with `s0_withVerifierInfra ks infra` (`VerifierInfraDeploy`, unconditionally inhabited via `verifierInfraDeploy_inhabited`), containing pre-deployed non-Pool accounts required by `ASQ8` (`128`/`256`-byte registry, `192`/`320`-byte entry, `56,503`-byte proof buffer, `1,768`-byte verifier checkpoint, `56,503`-byte forged-proof buffer, plus optional `extraNonPool` non-Pool accounts) while preserving `PreInitClean`, `¬ PoolTreeStateInv`, and mainnet 6-round rent (`111,835,440 ≤ 1,000,000,000`). `s0_withVerifierInfra_has_registry_and_blocks_pool_only_sizes` refutes Probe A2's Pool-only size premise directly on `deployState`. | **REPAIRED (proved)** |
| **B10-3** | In `nonvacuity_theoremB6_conditional`, `lawSeed i` used free `(rest i).outside`, allowing `H0` to have zero mass under `unifiedSeedMass` (Probe B1) | Defined `restH0 i := { rest i with outside := H0 }` and passed `restH0` into `lawSeed`, `hdom`, `observeTheftCollisionStrategy5`, and `theoremB6_inMemory`. Proved symbolically in `E2ETheoremB6ConditionalNonVacuity.lean` (`[propext, choice, Quot.sound]` only): `uploadOracleLaw_H0_pos`, `∀ i, 0 < (lawSeed i).mass (fun x => x.2.2.oracle = H0)` (`uploadSeedLaw_H0_pos`), and `0 < unifiedSeedMass 1 Phi_ideal lawSeed (fun _ x _ => x.2.2.oracle = H0)` (`unifiedSeedMass_H0_pos`). | **REPAIRED (proved)** |
| **B10-4** | `cDbl` spliced `192`-byte checkpoint bytes (`ca.data`) onto `maWdr`, exiting on `192 ≠ 208` (`InvalidNullifierMarkerAccount`) before `page_bytes_are_zero` or `NullifierAlreadyConsumed` (Probe C1) | Derived `txWdr_leaves_occupied_208_marker` in `E2EConditionalDoubleSpend.lean` via `terminal_root_marker_postS` + `encoded_marker_nonzero` directly from Round 3's committed `txWdr`, establishing that `txWdr` leaves `maWdr.key` Pool-owned with length `208` and `page_bytes_are_zero = .ok false`. `occupied_208_double_spend_from_withdrawal` constructs `cDbl` (`buildPostPayoutDblCall`) with that exact 208-byte occupied post-payout marker, passes the `i != 208` length guard, rejects unconditionally across all `H` and under `processTraceAt7S solanaSpec`, and returns exact `PoolV1ProgramError.NullifierAlreadyConsumed` whenever `decode_pool_v1_nullifier_marker` succeeds (`occupied_208_marker_classify_rejects_past_len_guard`). | **REPAIRED (proved)** |
| **B10-5** | Cryptographic forgery was standalone against `H_bad ≠ H0` and `nvEmittedPub nvData`, while Round 5 of `fullTs` was 4-byte `rejectedCallCond` (`[0,0,0,0]`) | Built concrete 55,815-byte `forgedProof55815` (`E2EConditionalForgeryProof.lean`, row `14` = `.maskSum 1`, rows `15..24` = zero polynomials, `Variant::S2` tag `2#u8`) passing `parse_packed_shape` and `canonical_scan`, and proved `forgedProof55815_verify_never_ok`: for EVERY oracle `H` (including `H0`) and EVERY public statement `pub`, `verify_unobserved (dig H) pub forgedProof55815 () ≠ .ok (.Ok ())` (`0 + 0 = 1` in `WideExact`). In `E2EConditionalForgery.lean`, `forged_call_rejected_all_oracles_at` puts `cForged` (`buildForgedCall`, swapping only `accounts[layoutWdr.proof_index]` to `infra.forgedProofKey`) directly into Round 5 of `fullTs` in both A5 and B6 as a real `"ASQ8"` call at `H0`, loading `inputsWdr` and failing cryptographically for all `H` (`committed = false`, vault unchanged). | **REPAIRED (proved)** |
| **B10-6** | Inherited B6–B9 limitations (`solanaSpecExecRunner` decoupling outside the 6 rounds, `Phi_real := Phi_ideal` at `ε = 0`, syntactic `ProgReadsBounded 1587` depth binders for `cWdr`/`cDbl`/`cForged`) | Retained explicitly as documented structural boundaries of the frozen `stepTx` / `loadedProgram` / `theoremB6_inMemory` interfaces. In `nonvacuity_theoremB6_conditional`, `hForgedDepth : ProgReadsBounded 1587` is carried alongside `hWdrDepth` and `hDblDepth` (`realisticOwnQ9 + 3 * 1587 = 28,429,511 ≤ 2^25 = realisticB6Work9`). | **DOCUMENTED (open structural boundary)** |

The exact split between what is proved unconditionally, what is derived from `ValidWithdrawalExecutes`, and what rests on `ValidWithdrawalExecutes` is:

- **Proved unconditionally in Lean (zero `ValidWithdrawalExecutes`, zero completeness rows):**
  - `verifierInfraDeploy_inhabited`, `s0_withVerifierInfra_preInitClean`, `s0_withVerifierInfra_not_poolTreeStateInv`, `s0_withVerifierInfra_payer_covers_six_round_rent`, `s0_withVerifierInfra_has_registry_and_blocks_pool_only_sizes`, `H0_in_campaignMass_support_cond`, `validWithdrawalExecutes_refutable` (`E2EValidWithdrawalExecutes.lean`).
  - `forgedProof55815_len`, `forgedProof55815_tag`, `forgedProof55815_parse_and_scan`, `forgedProof55815_verify_never_ok` (universal cryptographic rejection across all `H` and all `pub`, `E2EConditionalForgeryProof.lean`).
  - `occupied_208_marker_classify_rejects_past_len_guard` (208-byte occupied marker passes length guard and returns `NullifierAlreadyConsumed`), `unconditional_nonvacuity_init_deposit_ckpt_and_rejections` (`E2EConditionalDoubleSpend.lean`).
  - `uploadOracleLaw_H0_pos`, `uploadSeedLaw_H0_pos`, `unifiedSeedMass_H0_pos`, `witnessUadvCond_strict_query_lower_bounds`, `driver_sixRoundCond_visible` (`E2ETheoremB6ConditionalNonVacuity.lean`).
- **Derived in Lean from `ValidWithdrawalExecutes` plus the adopted soundness rows (zero completeness rows):**
  - Strict native vault debit (`0 < wplan.amount.val`, post-withdrawal vault strictly lower than post-checkpoint vault) and committed nullifier `nWdr` in `committedNullifiersForMaster` (`solanaSpecExecRunner_wdr_commits_at_H0_and_debits_vault`).
  - Exact 208-byte Pool-owned non-zero post-payout nullifier marker (`txWdr_leaves_occupied_208_marker`) and Round 4 double-spend `cDbl` reusing that 208-byte marker, rejecting with `NullifierAlreadyConsumed` across all `H` and under `processTraceAt7S solanaSpec` (`occupied_208_double_spend_from_withdrawal`).
  - `VerifierSevenAllocsOK`, Round 5 real `"ASQ8"` cryptographic forgery `cForged` at the same oracle `H0` carrying `forgedProof55815` (`forged_call_rejected_all_oracles_at`), failing across all `H` and rolling back with vault balance preserved.
  - `AgaveExecutesPoolEntrypointRow` across all 6 rounds and all oracles `H`, `SourceStart`, and full instantiation of `theoremA5` (`nonvacuity_theoremA5_conditional`) and `theoremB6_inMemory` / `theoremB6_unified` (`nonvacuity_theoremB6_conditional`).
- **Rests on `ValidWithdrawalExecutes` (supported empirically by signed devnet and LiteSVM payouts, not proved consistent in Lean):**
  - That the real Aeneas-translated `processTraceAt7S solanaSpec` succeeds sequentially on the four concrete calls `[cInit, cDep, cCkpt, cWdr]` from `s0_withVerifierInfra ks infra` at `H0`, and that `terminalCallSucceeded` returns `true` on `cWdr` at `H0`. (Plus, inside `nonvacuity_theoremA5_conditional` and `nonvacuity_theoremB6_conditional`, the cell-alignment binders `hPostMarkerCell` and `hForgedProofEntry` tying opaque `AccountInfo.data` cells to the physical post-withdrawal marker and deploy-state forged proof buffer bytes.)

### 20.3 Honest Refutation Record (`proofs/end-to-end/audit/AuditConditionalProbes.lean`)

Lean consistency of the real opaque-Aeneas `ValidWithdrawalExecutes` is **not claimed** because the opaque `AspisX1`/`AspisX2` carrier types (`AccountInfo`, `Rc`, `RefCell`, `Ref`, `Rent`, `Clock`, `Pubkey`) and Aeneas external axioms are uninterpreted inside Lean (Section 18 Obstructions 1 to 3). Instead, every Audit B6 to B10 refutation vector was rerun against the repaired suite, with the following honest outcomes:

| Refutation Attempt | Target | Outcome on `e2e-conditional2` |
|---|---|---|
| **Probe A1 (Refutability of real `ValidWithdrawalExecutes`)** | Malformed 1-account, 4-byte `"ASQ8"` call | **Refutation succeeds on malformed call (`validWithdrawalExecutes_refutable`)** — confirms the hypothesis is non-trivial and cannot be satisfied by stub calls. |
| **Probe A2 (Registry length `128`/`256` vs Pool-only `{0, 192, 384, 768, 8256}`)** | `s0_withVerifierInfra ks infra` + `ValidWithdrawalExecutes` + `AdoptedTxRows` | **Refutation attempt FAILED (`probe_B10_2_deployState_blocks_probeA2`)** — `s0_withVerifierInfra` already contains the non-Pool `128`/`256`-byte registry, `192`/`320`-byte entry, `56,503`-byte proof buffer, `1,768`-byte verifier checkpoint, and `56,503`-byte forged-proof buffer while preserving `PreInitClean`, `¬ PoolTreeStateInv`, and mainnet 6-round rent; Probe A2's Pool-only size premise is provably false on `deployState`. |
| **Probe B1 (`H0` outside B6 `uploadOracleLaw` / `unifiedSeedMass` support)** | `lawSeed i` and `unifiedSeedMass` in `nonvacuity_theoremB6_conditional` | **Refutation attempt FAILED (`probe_B10_3_H0_in_B6_seedLaw_and_unifiedSeedMass_support`)** — `restH0 i := { rest i with outside := H0 }` guarantees strictly positive mass for `H0` in `campaignMass`, every `lawSeed i`, and `unifiedSeedMass` (`[propext, choice, Quot.sound]` only). |
| **Probe C1 (`cDbl` wrong-length `192 ≠ 208` `InvalidNullifierMarkerAccount`)** | Round 4 `cDbl` marker classification | **Refutation attempt FAILED (`probe_auditB6_to_B10_battery_conditional`)** — `cDbl` reuses the exact `208`-byte Pool-owned non-zero post-payout marker left by `txWdr`, passes the `i != 208` length check, rejects unconditionally, and returns `PoolV1ProgramError.NullifierAlreadyConsumed` whenever `decode_pool_v1_nullifier_marker` succeeds. |
| **Probe E1 / B10-5 (Standalone forgery outside `fullTs` or at `H_bad ≠ H0`)** | Round 5 `cForged` in `fullTs` at `H0` | **Refutation attempt FAILED (`probe_auditB6_to_B10_battery_conditional`)** — Round 5 is a real `"ASQ8"` call `cForged` loading `inputsWdr` and carrying `forgedProof55815` (`55,815` B, tag `2#u8`, passing `parse_packed_shape` and `canonical_scan`), rejected cryptographically inside `verify_unobserved (dig H0)` (and every `H`) without leaving `fullTs`. |
| **B6–B9 regression probes** | `PreInitClean`, mainnet rent, `AS8C` checkpoint history `[0]`, 16 distinct `attKdfPoint9`, strict query lower bounds (`realisticOwnQ9 - 1`, `Within 15`) | **All green (`probe_auditB6_to_B10_battery_conditional`)** — zero regressions. |

### 20.4 Single-File Compile Receipts and Headline `#print axioms` Audit (18 December 2026)

Every changed and added module was compiled singly with `lake env lean -j3 -M7000` inside an isolated cgroup scope (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `swaps=0`) against the pinned objects of base revision `6ce5db2dd1e`.

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | SHA-256 (prefix 16) | `#print axioms` summary |
|---|---:|---:|---:|---:|---|---|
| `E2EValidWithdrawalExecutes` | 0 | 6.28 | 6,300,076 | 0 | `84f1d9872363de3d` | `verifierInfraDeploy_inhabited` (6), `s0_withVerifierInfra_has_registry_and_blocks_pool_only_sizes` (4), `validWithdrawalExecutes_refutable` (80): standard Lean axioms + frozen externals only; 0 `sorryAx`, 0 `ofReduceBool` |
| `E2EConditionalLayoutBridge` | 0 | 4.72 | 5,016,064 | 0 | `1fdccc3f2b2cc280` | `spend_layout_proof_index_eq`, `verifier_dispatch_cpi_proof0`, `verify_terminal_extracts_proof`: standard Lean axioms + frozen externals only; 0 `sorryAx`, 0 `ofReduceBool` |
| `E2EConditionalForgeryProof` | 0 | 2.34 | 4,426,936 | 0 | `343e856c108a3cbc` | `forgedProof55815_len`, `forgedProof55815_tag`, `forgedProof55815_parse_and_scan`, `forgedProof55815_verify_never_ok` (8): standard Lean axioms + frozen externals only; 0 `sorryAx`, 0 `ofReduceBool` |
| `E2EConditionalForgery` | 0 | 3.73 | 6,258,200 | 0 | `88bd1ec7aed7881f` | `terminalCallSucceeded_extracts_proof_and_verify`, `forged_call_rejected_all_oracles_at`, `forged_call_rejected_all_oracles`: standard Lean axioms + frozen externals only; 0 `sorryAx`, 0 `ofReduceBool` |
| `E2EConditionalDoubleSpend` | 0 | 3.85 | 6,282,444 | 0 | `7568b66c99d6c291` | `occupied_208_marker_classify_rejects_past_len_guard` (12), `txWdr_leaves_occupied_208_marker`, `occupied_208_double_spend_from_withdrawal`, `unconditional_nonvacuity_init_deposit_ckpt_and_rejections` (15): 0 `sorryAx`, 0 `ofReduceBool` |
| `E2ETheoremA5ConditionalNonVacuity` | 0 | 5.70 | 6,336,356 | 0 | `750aa2d1a7a0e08d` | `nonvacuity_theoremA5_conditional` (89), `theoremA5` (89): 0 completeness rows, 0 `ValidWithdrawalExecutes`, 0 `sorryAx`, 0 `ofReduceBool` |
| `E2ETheoremB6ConditionalNonVacuity` | 0 | 9.13 | 6,467,496 | 0 | `ff070f67eede99e1` | `uploadOracleLaw_H0_pos` (3), `uploadSeedLaw_H0_pos` (3), `unifiedSeedMass_H0_pos` (3), `nonvacuity_theoremB6_conditional` (114), `theoremB6_inMemory` (114), `theoremB6_unified` (114): 0 completeness rows, 0 `ValidWithdrawalExecutes`, 0 `sorryAx`, 0 `ofReduceBool` |
| `audit/AuditConditionalProbes` | 0 | 4.27 | 6,277,888 | 0 | `7e84d043087d9b93` | `probe_B10_2_deployState_blocks_probeA2` (9), `probe_B10_3_H0_in_B6_seedLaw_and_unifiedSeedMass_support` (3), `probe_auditB6_to_B10_battery_conditional` (80), plus headline `#print axioms` audit below |

**Headline soundness `#print axioms` audit (`audit/AuditConditionalProbes.lean`)**:

- `AspisE2E.TheoremA.theoremA5`: 89 axioms (`propext`, `choice`, `Quot.sound`, and 86 frozen Aeneas/Rust opaque externals). Uses neither `ValidWithdrawalExecutes` nor any completeness row; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `SameHashBytes`, zero `ClaimsBoxOK`.
- `AspisE2E.TheoremB6.theoremB6_unified`: 114 axioms (`propext`, `choice`, `Quot.sound`, and 111 frozen Aeneas/Rust opaque externals). Uses neither `ValidWithdrawalExecutes` nor any completeness row; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `SameHashBytes`, zero `ClaimsBoxOK`.
- `AspisE2E.TheoremB6.theoremB6_inMemory`: 114 axioms (identical closure to `theoremB6_unified`). Uses neither `ValidWithdrawalExecutes` nor any completeness row; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `SameHashBytes`, zero `ClaimsBoxOK`.


---

## 21. Audit B11 Repairs to Conditional End-to-End Non-Vacuity (18 December 2026)

Independent audit B11 (`docs/end-to-end/AUDIT-B11.md` and `proofs/end-to-end/audit/AuditB11Indep.lean`) identified five findings in the Section 20 conditional non-vacuity files (`B11-1` through `B11-5`). On branch `e2e-conditional3` (branched from `e2e-sound` at `45c8d3fe192` against the frozen HVZK release pin `1b85fbcc301`), all five findings are addressed without modifying any headline soundness file (`E2ETheoremA4.lean`, `E2ETheoremA5.lean`, `E2ETheoremB5.lean`, `E2ETheoremB6.lean`, or any soundness dependency) and without introducing any completeness row, universal hypothesis inside `ValidWithdrawalExecutes`, or new Lean axiom.

### 21.1 Final `ValidWithdrawalExecutes` Quoted Verbatim in Full (`proofs/end-to-end/E2EValidWithdrawalExecutes.lean`)

`ValidWithdrawalExecutes` is a Lean `Prop` (never a Lean `axiom`) stating only concrete execution facts about one concrete devnet-ordered lifecycle history `[cInit ("AS8I"), cDep ("AS8D"), cCkpt ("AS8C"), uploadProofsCall (non-Pool), cWdr ("ASQ8")]` (plus concrete-history `AccountInfo.data` cell alignment and concrete-call syntactic query-depth bounds for the derived rejected rounds `cDbl` and `cForged`) starting from `deployState := s0_devnetDeploy ks infra` at one fixed oracle `H0`. It contains zero universal quantifiers, zero completeness rows, and zero redundant `step*.committed = true` conjuncts.

```lean
def ValidWithdrawalExecutes
    (dc : DataCells) (lc : LamportCells)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (infra : VerifierInfraDeploy (mkPreGenesisKeys7 pool token system rows.bytesRow))
    (envOf : (Bytes → State) → Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (H0 : Bytes → State)
    (cInit cDep cCkpt cWdr : TerminalCall Unit) : Prop :=
  let ks := mkPreGenesisKeys7 pool token system rows.bytesRow
  let deployState := s0_devnetDeploy ks infra
  let runner := devnetExecRunner infra rows.unsigned rows.signed rows.verifier
    rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf
  let step0 := stepTx pool runner deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H0, []⟩
  let step1 := stepTx pool runner step0.2 ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H0, []⟩
  let step2 := stepTx pool runner step1.2 ⟨.terminal cCkpt, (ShaCall.terminal cCkpt).run dc lc H0, []⟩
  let step3 := stepTx pool runner step2.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H0, []⟩
  let step4 := stepTx pool runner step3.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H0, []⟩
  -- 1–4. Round 0 (`AS8I` pool initialization on `pool` / `ks.master`; `DEVNET-HVZK.md` §4.2 `pool-init`):
  cInit.pool = pool ∧
  cInit.data.val.take 4 = magicAS8I_cond ∧
  (∃ mInitAcc, Slice.index_usize cInit.accounts 0#usize = .ok mInitAcc ∧ mInitAcc.key = ks.master) ∧
  (∃ logInit, processTraceAt7S solanaSpec (envOf H0 cInit.data) pool cInit.accounts cInit.data [] = .ok (.Ok (), logInit)) ∧
  -- 5–7. Round 1 (`AS8D` native-SOL deposit on `pool`; `DEVNET-HVZK.md` §3, `DEVNET.md` LiteSVM):
  cDep.pool = pool ∧
  cDep.data.val.take 4 = magicAS8D_cond ∧
  (∃ logDep, processTraceAt7S solanaSpec (envOf H0 cDep.data) pool cDep.accounts cDep.data [] = .ok (.Ok (), logDep)) ∧
  -- 8–10. Round 2 (`AS8C` checkpoint 0 creation on `pool`; `DEVNET-HVZK.md` §4.2 `checkpoint 0`):
  cCkpt.pool = pool ∧
  cCkpt.data.val.take 4 = magicAS8C_cond ∧
  (∃ logCkpt, processTraceAt7S solanaSpec (envOf H0 cCkpt.data) pool cCkpt.accounts cCkpt.data [] = .ok (.Ok (), logCkpt)) ∧
  -- 11. Post-`AS8I`/`AS8D`/`AS8C` native vault initialized and funded above rent (`DEVNET-HVZK.md` §3 vault `76,329,600` lamports):
  (NativeVaultShape pool (step2.2 ks.vault) ∧ 890880 ≤ (step2.2 ks.vault).copied_lamports.val) ∧
  -- 12–17. Round 4 (valid native-SOL `ASQ8` withdrawal at fixed oracle `H0`; `DEVNET.md` 14 Dec 2026 8/8 matrix payments):
  cWdr.pool = pool ∧
  hasTerminalMagic cWdr.data ∧
  (∃ mWdrAcc, Slice.index_usize cWdr.accounts 0#usize = .ok mWdrAcc ∧ mWdrAcc.key = ks.master) ∧
  IsNativeVaultWithdrawal9 pool ks.vault cWdr ∧
  (∃ logWdr, processTraceAt7S solanaSpec (envOf H0 cWdr.data) pool cWdr.accounts cWdr.data [] = .ok (.Ok (), logWdr)) ∧
  terminalCallSucceeded pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true ∧
  -- 18. Concrete-history `AccountInfo.data` cell alignment for Round 5 (post-payout marker in `step4.2`)
  --     and Round 6 (uploaded forged proof buffer in `step3.2`), plus concrete syntactic query-depth bound
  --     `ProgReadsBounded 1587` on the three concrete `"ASQ8"` calls (`DEVNET.md` 14 Dec 2026 12/12 on-chain
  --     negative/replay rejections & 40/40 LiteSVM `w24_lifecycle_negative`; bounded ≤ 1,587 SHA-256 queries):
  (∃ (inputsWdr : pair_forest.TerminalInputsV1) (is_nativeWdr : Bool)
     (layoutWdr : pair_forest.PairForestSpendLayoutV1)
     (maWdr proofAccWdr : solana_account_info.AccountInfo)
     (postMarkerCell forgedProofCell : AspisX2.alloc.rc.Rc (AspisX2.core.cell.RefCell (Slice U8))),
    pair_forest.load_terminal_inputs_v1 pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr) ∧
    vault.is_native_sol_identity_v1 inputsWdr.master.identity = .ok is_nativeWdr ∧
    pair_forest.plan_pair_forest_spend_layout_v1 pool cWdr.accounts
      inputsWdr.lane inputsWdr.withdrawal inputsWdr.has_fee is_nativeWdr inputsWdr.hints = .ok (.Ok layoutWdr) ∧
    Slice.index_usize cWdr.accounts layoutWdr.marker_index = .ok maWdr ∧
    Slice.index_usize cWdr.accounts layoutWdr.proof_index = .ok proofAccWdr ∧
    (cellBytes1 ∘ dc) postMarkerCell = (step4.2 maWdr.key).copied_data.deref ∧
    (cellBytes1 ∘ dc) forgedProofCell = (step3.2 infra.forgedProofKey).copied_data.deref ∧
    let cDbl := buildPostPayoutDblCall cWdr layoutWdr.marker_index maWdr step4.2 postMarkerCell
    let cForged := buildForgedCallWithMarker cWdr layoutWdr.marker_index maWdr step4.2 postMarkerCell
      layoutWdr.proof_index proofAccWdr infra.forgedProofKey infra.proofOwner forgedProofCell
    ProgReadsBounded 1587 (toHonestProg (cWdr.canonicalProgram dc lc)) ∧
    ProgReadsBounded 1587 (toHonestProg (cDbl.canonicalProgram dc lc)) ∧
    ProgReadsBounded 1587 (toHonestProg (cForged.canonicalProgram dc lc)))
```

### 21.2 Complete Conjunct-by-Conjunct Evidence Table for `ValidWithdrawalExecutes`

| # | Conjunct | Quantifier shape | Devnet / LiteSVM empirical evidence |
|---:|---|---|---|
| 1 | `cInit.pool = pool` | Concrete ground equality | `build/proofs/devnet-hvzk-20261210/DEVNET-HVZK.md` §4.2: `pool-init` targets deployed Pool `FWWkFSxs9ZnbxLaqEmvCZYRRE9SZT9SJWV2tDADYr15t`. |
| 2 | `cInit.data.val.take 4 = magicAS8I_cond` | Concrete ground equality | `DEVNET-HVZK.md` §4.2: `pool-init` instruction carries `"AS8I"` magic. |
| 3 | `∃ mInitAcc, cInit.accounts[0] = .ok mInitAcc ∧ mInitAcc.key = ks.master` | Existential over concrete `AccountInfo` | `DEVNET-HVZK.md` §4.2: account 0 of `pool-init` is the native-SOL master `CuQyJ9rW79FXNDMhX4WxfcKNUYrhTK3viZEmKgn6i7dx`. |
| 4 | `∃ logInit, processTraceAt7S solanaSpec (envOf H0 cInit.data) pool cInit.accounts cInit.data [] = .ok (.Ok (), logInit)` | Concrete-history execution witness | `DEVNET-HVZK.md` §4.2: `pool-init` tx `3dv9oK8A...` succeeded on live devnet (and local validator rehearsal). |
| 5 | `cDep.pool = pool` | Concrete ground equality | `DEVNET-HVZK.md` §3: native deposit targets the deployed Pool program. |
| 6 | `cDep.data.val.take 4 = magicAS8D_cond` | Concrete ground equality | `DEVNET-HVZK.md` §3: deposit instruction carries `"AS8D"` magic. |
| 7 | `∃ logDep, processTraceAt7S solanaSpec (envOf H0 cDep.data) pool cDep.accounts cDep.data [] = .ok (.Ok (), logDep)` | Concrete-history execution witness | `DEVNET-HVZK.md` §3 (`deposit 0.100 SOL`) and `docs/v2-128/DEVNET.md` LiteSVM `w24_lifecycle_negative` positive controls. |
| 8 | `cCkpt.pool = pool` | Concrete ground equality | `DEVNET-HVZK.md` §4.2: checkpoint creation targets the deployed Pool program. |
| 9 | `cCkpt.data.val.take 4 = magicAS8C_cond` | Concrete ground equality | `DEVNET-HVZK.md` §4.2: checkpoint creation carries `"AS8C"` magic. |
| 10 | `∃ logCkpt, processTraceAt7S solanaSpec (envOf H0 cCkpt.data) pool cCkpt.accounts cCkpt.data [] = .ok (.Ok (), logCkpt)` | Concrete-history execution witness | `DEVNET-HVZK.md` §4.2: `checkpoint 0` tx `33iBZy5v...` succeeded on live devnet. |
| 11 | `NativeVaultShape pool (step2.2 ks.vault) ∧ 890880 ≤ (step2.2 ks.vault).copied_lamports.val` | Concrete post-Round-2 state fact | `DEVNET-HVZK.md` §3: after `pool-init`, deposit, and `checkpoint 0`, the Pool-owned native vault holds `76,329,600 = 329,600 + 76 × 10^6` lamports (`≥ 890,880` rent exemption). |
| 12 | `cWdr.pool = pool` | Concrete ground equality | `DEVNET.md` (14 Dec 2026 live devnet 4.5.0): SOL withdrawal targets the deployed Pool program. |
| 13 | `hasTerminalMagic cWdr.data` | Concrete ground predicate | `DEVNET.md` (14 Dec 2026) and `DEVNET-HVZK.md` §3: native withdrawal carries `"ASQ8"` terminal magic. |
| 14 | `∃ mWdrAcc, cWdr.accounts[0] = .ok mWdrAcc ∧ mWdrAcc.key = ks.master` | Existential over concrete `AccountInfo` | `DEVNET-HVZK.md` §3: account 0 of `"ASQ8"` withdrawal is the Pool master account. |
| 15 | `IsNativeVaultWithdrawal9 pool ks.vault cWdr` | Concrete-call predicate | `DEVNET.md` (14 Dec 2026): native SOL withdrawal debiting the Pool's native vault (fee 0 at 1,217,905 CU; fee 37 at 1,222,263 CU). |
| 16 | `∃ logWdr, processTraceAt7S solanaSpec (envOf H0 cWdr.data) pool cWdr.accounts cWdr.data [] = .ok (.Ok (), logWdr)` | Concrete-history execution witness | `DEVNET.md` (14 Dec 2026): 8/8 matrix payments settled in one Transaction V1 on live devnet and local Agave 4.4.2. |
| 17 | `terminalCallSucceeded pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true` | Concrete ground equality at fixed `H0` | `DEVNET.md` (14 Dec 2026): verifier CPI returned accepted afterstate and Pool settled the native SOL withdrawal at the real SHA-256 oracle `H0`. |
| 18 | Existential over concrete `(inputsWdr, is_nativeWdr, layoutWdr, maWdr, proofAccWdr, postMarkerCell, forgedProofCell)`: concrete `load_terminal_inputs_v1`/`plan_pair_forest_spend_layout_v1`/index facts, `EntryData` cell links `(cellBytes1 ∘ dc) postMarkerCell = (step4.2 maWdr.key).copied_data.deref` and `(cellBytes1 ∘ dc) forgedProofCell = (step3.2 infra.forgedProofKey).copied_data.deref`, and concrete syntactic depth `ProgReadsBounded 1587` on `cWdr`, `cDbl`, `cForged` | Concrete-history existential (zero universal quantifiers) | `DEVNET.md` (14 Dec 2026): 12/12 on-chain negative/replay rejections and 40/40 LiteSVM `w24_lifecycle_negative`; Agave deserialises on-chain account bytes (`step4.2` marker, `step3.2` uploaded forged proof) into `AccountInfo.data` cells, and every `"ASQ8"` call issues at most `2` Pool + `1,585` Verifier = `1,587` SHA-256 queries (syntactic depth is unprovable from `Realizes` in Lean solely due to frozen `loadedProgram`'s `Classical.choose`, `AuditB7Indep.realizes_not_implies_progReadsBounded`). |

### 21.3 Before/After Premise Ledger and Audit B11 Disposition

| Audit ID | Finding in Section 20 (`e2e-conditional2`) | Disposition in `e2e-conditional3` | Status |
|---|---|---|---|
| **B11-1** | Extra non-adopted binders outside `ValidWithdrawalExecutes` in A5 (`hInfraForgedTail`, `postMarkerCell`/`hPostMarkerEntry`, `forgedProofCell`/`hForgedProofEntry`, `BoxArrayFromVec8 Lane12`, `hInitBody`) and B6 (same plus `hWdrDepth`, `hDblDepth`, `hForgedDepth`) | **Before (A5):** 5 extra concrete/cell binders + 2 universal `SourceStart` binders. **After:** `hInfraForgedTail` moved into `VerifierInfraDeploy` (`hForgedProofTail`, constructively inhabited); `postMarkerCell`/`hPostMarkerEntry`, `forgedProofCell`/`hForgedProofEntry`, and B6's `hWdrDepth`/`hDblDepth`/`hForgedDepth` moved into `ValidWithdrawalExecutes` Conjunct 18 (concrete-history existential, zero universal quantifiers). **Obstruction proved** for the two universal `SourceStart` `O-ref` binders (`BoxArrayFromVec8 Lane12` and `hInitBody`) in `sourceStart_boxArray_and_initBody_obstruction` (`E2EValidWithdrawalExecutes.lean`); neither is placed in `ValidWithdrawalExecutes`. Added `nonvacuity_theoremA4_conditional` and `nonvacuity_theoremB5_conditional` taking **strictly zero** non-adopted binders (`ValidWithdrawalExecutes` + adopted rows only); `nonvacuity_theoremA5_conditional` and `nonvacuity_theoremB6_conditional` carry **only** those two formally obstructed universal `SourceStart` fields in addition to `ValidWithdrawalExecutes` and adopted rows. | **REPAIRED (concrete binders eliminated; universal `SourceStart` obstruction proved)** |
| **B11-2** | Round 5 `cForged` retained stale pre-payout marker `maWdr` (Probe D2), lacked `processTraceAt7S solanaSpec` rejection proof, and mislabelled `forgedProof55815`'s round-0 sumcheck boundary check (`0 + 0 ≠ 1`) as a cryptographic rejection | **Repaired:** Round 6 (`cForged := derivedForgedCallWithMarkerCond`, via `buildForgedCallWithMarker`) replaces **both** `accounts[layoutWdr.marker_index]` (with the current post-payout 208-byte occupied marker from `step4.2`) **and** `accounts[layoutWdr.proof_index]` (with the uploaded 56,503-byte forged proof buffer from Round 3). `forged_call_with_marker_rejected_all_oracles_at` (`E2EConditionalForgery.lean`) proves rejection under **both** `oracleSpec dc lc H` (for all `H`) **and** `processTraceAt7S solanaSpec` (for all `env`), plus explicit `Slice.index_usize cForged.accounts layoutWdr.marker_index = .ok postMarkerAcc`. Across all docstrings and theorems, `forgedProof55815`'s rejection at sumcheck round 0 (`Error::Boundary 0`: `0 + 0 ≠ 1`) is labelled honestly as an **oracle-independent protocol-consistency rejection**, not a cryptographic one. An oracle-dependent forged proof was not added because exposing Fiat-Shamir duplex challenge binding through `AspisSemanticSumcheckEquations` is not cheap. | **REPAIRED (proved & honestly labelled)** |
| **B11-3** | Deploy state `s0_withVerifierInfra` pre-funded `ks.vault` as Pool-owned with `5,890,880` lamports before `AS8I`/`AS8D`, pre-uploaded proof buffers before `AS8C`, used synthetic keys, and `verifierInfraDeploy_inhabited` emitted all-zero buffers failing `hInfraForgedTail` and registry V1/V2 decoding (Probe A2b) | **Repaired:** Replaced with `s0_devnetDeploy ks infra` (`E2EValidWithdrawalExecutes.lean`): `ks.vault`, `infra.proofKey`, and `infra.forgedProofKey` all start **System-owned with `0` lamports and `0` bytes** before `AS8I`/`AS8D`/`AS8C`. Proof upload moves to **Round 3** (`uploadProofsCall infra`, non-Pool `.direct` call targeting `infra.proofOwner ≠ pool`, `ProgReadsBounded 0` proved via `uploadProofsCall_progReadsBounded_zero`, preserving `ks.vault` identically via `devnetExecRunner_upload_post`), yielding a 7-round devnet-ordered lifecycle (`nPre = 4`, `nCamp = 3`, `submissions = 7`). `VerifierInfraDeploy` now requires BOTH `AspisX2` and `AspisX1` `decode_verifier_registry_v2` and `decode_verifier_registry_entry_v2` decoding plus `hForgedProofTail`; `mkConcreteVerifierInfraDeploy` / `verifierInfraDeploy_inhabited` constructs a non-zero witness via `E2EConditionalV2Registry.lean` (`registryV2Image35`, `entryV2Image35`, and `prependHeader688 forgedProof55815`) satisfying every conjunct. **Explicit PDA-dependence note:** inspection of `E2ETheoremA5.lean`, `E2ETheoremB6.lean`, and `DoubleSpendRowsE2E` confirms that **no** headline hypothesis depends on `master`, `vault`, `laneKeys`, `rootPage`, `priorMarker`, `registryKey`, or `entryKey` being genuine `find_program_address`/`create_program_address` outputs (the only key constraint in the headline statements is `SourceStart.hMasterBytes : Pubkey.to_bytes master = .ok masterBytes`); therefore synthetic keys from `mkPreGenesisKeys7` are retained and documented explicitly. | **REPAIRED (proved & PDA independence documented)** |
| **B11-4** | (i) Rent check omitted vault (`890,880`), checkpoint (`2,227,200`), marker (`2,338,560`), and 1-unit deposit (`1,000,000`); (ii) 4 redundant `step*.committed = true` conjuncts in `ValidWithdrawalExecutes`; (iii) stale Section 19 header comments in `E2ETheoremB6ConditionalNonVacuity.lean`; (iv) `solanaSpecExecRunner` committed arbitrary `.direct` calls | (i) `s0_devnetDeploy_payer_covers_seven_round_rent` proves the full 7-round mainnet lamport budget `3,563,520 + 8 × 6,236,160 + 58,352,640 + 890,880 + 2,227,200 + 2,338,560 + 1,000,000 + 7 × 5,000 = 118,297,080 ≤ 1,000,000,000`. (ii) All 4 redundant `step*.committed = true` conjuncts removed. (iii) Header comments in `E2ETheoremB6ConditionalNonVacuity.lean` updated completely for the 7-round B11 suite. (iv) `devnetExecRunner` commits `.direct` **only** when `ix.program_id = infra.proofOwner`, rejecting all other `.direct` calls (`probe_B11_B_devnetDeploy_vault_and_proofs_uninitialized_and_upload_after_ckpt`). | **REPAIRED (proved)** |
| **B11-5** | `hFeePayerAll` was quantified over all `fullTs` instead of `campTxs` as in `theoremA5`/`theoremB6_inMemory` | Narrowed back to `campTxs` ONLY in all four theorems (`nonvacuity_theoremA4_conditional`, `nonvacuity_theoremA5_conditional`, `nonvacuity_theoremB5_conditional`, `nonvacuity_theoremB6_conditional`), matching `theoremA4`, `theoremA5`, `theoremB5_inMemory`, and `theoremB6_inMemory` verbatim. `hNatInit` is proved directly across all `H` from `ValidWithdrawalExecutes` Conjunct 11, `devnetExecRunner_nonTerminal_after_indep`, and `devnetExecRunner_upload_post`. | **REPAIRED (proved)** |

### 21.4 Formal Obstruction for the Two Universal `SourceStart` `O-ref` Binders (`sourceStart_boxArray_and_initBody_obstruction`)

In `proofs/end-to-end/E2EValidWithdrawalExecutes.lean`, `sourceStart_boxArray_and_initBody_obstruction` proves (using only `[propext, choice, Quot.sound]` plus the opaque Aeneas declaration symbols) why neither universal `SourceStart` field inherited from frozen `theoremA5` / `theoremB6_inMemory` can be discharged from the owner-adopted runtime rows and concrete-history facts alone:

1. **`BoxArrayFromVec8 Lane12`** (`∀ v s arr, into_boxed_slice v = .ok s → try_from s = .ok (.Ok arr) → arr.val = v.val`): there exist total non-failing interpretations of `alloc.vec.Vec.into_boxed_slice` and `BoxArray.try_from` that violate `BoxArrayFromVec8ParamCond T` for any inhabited `T`, and neither opaque external is constrained by any owner-adopted runtime row.
2. **`hInitBody` (`indexedBodyRows` / `RuntimeCopyAt`)**: there exist `u, s, v, w, lp, execute`, `before`, `copy`, and a 1-entry `invoke_signed_copy_owner_and_account_v1` log satisfying all three adopted rows `CopyOwnerAndAccountFrame s`, `SignedCopyCpiReadbackRow32 execute u s v w lp before log32`, and `AllocatePreservesOwnerRow system u s v w before log`, yet `∀ body : Execution21, ¬ indexedBodyRows u s before body log` whenever `IndexedInitCopyRecord key copy rec0` holds with `copy ≠ before key`.

Because both are universal statements, neither is placed inside `ValidWithdrawalExecutes`. On `theoremA4` and `theoremB5_inMemory` (which do not require `SourceStart`), `nonvacuity_theoremA4_conditional` and `nonvacuity_theoremB5_conditional` take **zero** non-adopted binders; on `theoremA5` and `theoremB6_inMemory`, `nonvacuity_theoremA5_conditional` and `nonvacuity_theoremB6_conditional` carry **only** these two formally obstructed universal `SourceStart` fields in addition to `ValidWithdrawalExecutes` and the adopted rows.

### 21.5 Audit B6–B11 Probe Verification (`proofs/end-to-end/audit/AuditConditionalProbes.lean`)

All Audit B6–B11 probes were rerun against the repaired `e2e-conditional3` suite with zero `False` derivable:

| Probe | Theorem in `AuditConditionalProbes.lean` | Result |
|---|---|---|
| **Probe A1 (Refutability of real `ValidWithdrawalExecutes`)** | `probe_B11_A1_malformed_asq8_refutes_validWithdrawalExecutes` & `validWithdrawalExecutes_refutable` | **Confirmed (proved)** — 1-account 4-byte `"ASQ8"` fails both `terminalCallSucceeded` and `processTraceAt7S solanaSpec`, refuting `ValidWithdrawalExecutes`; `[0,0,0,0]` magic also refutes it. |
| **Probe A2a & A2b (Deploy state & constructive V2-decoding inhabitant)** | `probe_B11_A2_deployState_blocks_probeA2_and_constructive_inhabitant_decodes` | **Repaired (proved)** — `mkConcreteVerifierInfraDeploy` satisfies `PreInitClean`, `¬ PoolTreeStateInv`, full 7-round mainnet rent (`118,297,080 ≤ 1,000,000,000`), blocks Pool-only `{0, 192, 384, 768, 8256}`, decodes under BOTH `AspisX1` and `AspisX2` V2 registry & entry decoders, and satisfies `forgedProofData.deref.val.drop 688 = forgedProof55815.val`. |
| **Probe B & F2 (Devnet ordering & `.direct` restriction)** | `probe_B11_B_devnetDeploy_vault_and_proofs_uninitialized_and_upload_after_ckpt` | **Repaired (proved)** — `ks.vault`, `proofKey`, and `forgedProofKey` start System-owned with `0` lamports and `0` bytes; Round-3 `uploadProofsCall` uploads both 56,503 B buffers after `AS8C`, preserves `ks.vault`, and has `ProgReadsBounded 0`; non-upload `.direct` calls (`program_id ≠ infra.proofOwner`) are rejected (`committed = false`). |
| **Probe E (`H0` in B6 `unifiedSeedMass` support)** | `probe_B11_E_H0_in_B6_seedLaw_and_unifiedSeedMass_support` | **Confirmed (proved)** — strictly positive mass for `H0` in `campaignMass`, every `uploadSeedLaw`, and `unifiedSeedMass` (`[propext, choice, Quot.sound]` only). |
| **Probes C, D, F (208-byte `cDbl`, B11-2 `cForged`, B6–B9 invariants)** | `probe_auditB6_to_B11_battery_conditional` | **Repaired (proved, zero cell binders)** — Round 5 `cDbl` passes 208-byte guard and returns `NullifierAlreadyConsumed`; Round 6 `cForged` carries current post-payout 208-byte marker at `marker_index` and `forgedProof55815` at `proof_index`, rejects via protocol-consistency at round 0 and rejects under BOTH `oracleSpec dc lc H` (all `H`) AND `processTraceAt7S solanaSpec` (all `env`); 16 distinct `attKdfPoint9`, distinct magics, post-`AS8C` checkpoint `[0]`, and strict query lower bounds (`realisticOwnQ9 - 1`, `Within 15`) all hold. |

### 21.6 Single-File Capped Compile Receipts and Headline `#print axioms` Audit (18 December 2026)

Every modified and added module was compiled singly with `lake env lean -j3 -M7000` inside an isolated cgroup scope (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `swaps=0`) against the pinned objects of base revision `45c8d3fe192` (`E2EConditionalLayoutBridge.lean` was unchanged at SHA-256 `1fdccc3f2b2cc280`).

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | SHA-256 (prefix 16) | `#print axioms` summary |
|---|---:|---:|---:|---:|---|---|
| `E2EConditionalForgeryProof` | 0 | 2.41 | 4,463,508 | 0 | `0adfb3e22ef8123b` | `forgedProof55815_len`, `forgedProof55815_tag`, `forgedProof55815_parse_and_scan`, `forgedProof55815_verify_never_ok` (8): 0 `sorryAx`, 0 `ofReduceBool` |
| `E2EConditionalV2Registry` | 0 | 2.35 | 4,668,504 | 0 | `3423ddecb9a972ee` | `concreteRegV2_decode_x2` (3), `concreteRegV2_decode_x1` (3), `concreteEntryV2_decode_x2` (3), `concreteEntryV2_decode_x1` (3), `concreteForgedProofVec_len` (3), `concreteForgedProofVec_tail` (3): `[propext, choice, Quot.sound]` only |
| `E2EValidWithdrawalExecutes` | 0 | 5.31 | 6,469,652 | 0 | `e82717996fad68a2` | `verifierInfraDeploy_inhabited` (6), `s0_devnetDeploy_has_registry_and_blocks_pool_only_sizes` (4), `sourceStart_boxArray_and_initBody_obstruction` (10), `uploadProofsCall_progReadsBounded_zero`, `validWithdrawalExecutes_refutable` (80): 0 `sorryAx`, 0 `ofReduceBool` |
| `E2EConditionalDoubleSpend` | 0 | 3.93 | 6,437,804 | 0 | `58a4e78b4bde8074` | `occupied_208_marker_classify_rejects_past_len_guard` (12), `txWdr_leaves_occupied_208_marker`, `occupied_208_double_spend_from_withdrawal`, `unconditional_nonvacuity_init_deposit_ckpt_and_rejections` (15): 0 `sorryAx`, 0 `ofReduceBool` |
| `E2EConditionalForgery` | 0 | 3.90 | 6,441,184 | 0 | `793a1c5d4081ee8a` | `terminalCallSucceeded_extracts_proof_and_verify`, `forged_call_rejected_all_oracles_at`, `forged_call_with_marker_rejected_all_oracles_at` (80): 0 `sorryAx`, 0 `ofReduceBool` |
| `E2ETheoremA5ConditionalNonVacuity` | 0 | 6.31 | 6,526,460 | 0 | `9273fd5ce5fd2196` | `nonvacuity_theoremA4_conditional` (89), `nonvacuity_theoremA5_conditional` (89), `theoremA5` (89): 0 completeness rows, 0 `ValidWithdrawalExecutes`, 0 `sorryAx`, 0 `ofReduceBool` |
| `E2ETheoremB6ConditionalNonVacuity` | 0 | 8.06 | 6,601,708 | 0 | `63280397619634f2` | `uploadSeedLaw_H0_pos` (3), `unifiedSeedMass_H0_pos` (3), `nonvacuity_theoremB5_conditional` (114), `nonvacuity_theoremB6_conditional` (114), `theoremB6_inMemory` (114), `theoremB6_unified` (114): 0 completeness rows, 0 `ValidWithdrawalExecutes`, 0 `sorryAx`, 0 `ofReduceBool` |
| `audit/AuditConditionalProbes` | 0 | 5.42 | 6,459,960 | 0 | `bd46cdeb83945f70` | `probe_B11_A1` (80), `probe_B11_A2` (9), `probe_B11_B` (80), `probe_B11_E` (3), `probe_auditB6_to_B11_battery_conditional` (80), plus headline `#print axioms` audit below |

**Headline soundness `#print axioms` audit (`audit/AuditConditionalProbes.lean`)**:

- `AspisE2E.TheoremA.theoremA4`: 89 axioms (`propext`, `choice`, `Quot.sound`, and 86 frozen Aeneas/Rust opaque externals). Uses neither `ValidWithdrawalExecutes` nor any completeness row; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `SameHashBytes`, zero `ClaimsBoxOK`.
- `AspisE2E.TheoremA.theoremA5`: 89 axioms (identical closure to `theoremA4`). Uses neither `ValidWithdrawalExecutes` nor any completeness row; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `SameHashBytes`, zero `ClaimsBoxOK`.
- `AspisE2E.TheoremB5.theoremB5_inMemory`: 114 axioms (`propext`, `choice`, `Quot.sound`, and 111 frozen Aeneas/Rust opaque externals). Uses neither `ValidWithdrawalExecutes` nor any completeness row; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `SameHashBytes`, zero `ClaimsBoxOK`.
- `AspisE2E.TheoremB6.theoremB6_unified`: 114 axioms (identical closure to `theoremB5_inMemory`). Uses neither `ValidWithdrawalExecutes` nor any completeness row; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `SameHashBytes`, zero `ClaimsBoxOK`.
- `AspisE2E.TheoremB6.theoremB6_inMemory`: 114 axioms (identical closure to `theoremB6_unified`). Uses neither `ValidWithdrawalExecutes` nor any completeness row; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `SameHashBytes`, zero `ClaimsBoxOK`.

---

## 22. Audit B12 Repairs to Conditional End-to-End Non-Vacuity (18 December 2026)

Independent audit B12 (`docs/end-to-end/AUDIT-B12.md` and `proofs/end-to-end/audit/AuditB12Indep.lean`) evaluated the Section 21 conditional non-vacuity files and recorded five findings (`B12-1` through `B12-5`). Under the owner decision of 18 December 2026, payout-branch non-vacuity rests on one named concrete-history hypothesis, `ValidWithdrawalExecutes`, supported by devnet and LiteSVM evidence, with no other free non-headline hypothesis and no completeness rows in the conditional examples. On branch `e2e-conditional4` (branched from `e2e-sound` at `0f68da8702c` against the frozen HVZK release pin `1b85fbcc301`), findings `B12-1`, `B12-2`, `B12-4`, and `B12-5` are repaired while leaving every headline soundness file (`E2ETheoremA4.lean`, `E2ETheoremA5.lean`, `E2ETheoremB5.lean`, `E2ETheoremB6.lean`, `E2EPortHNightCanonicalCall.lean`, and their dependencies) untouched and introducing zero new Lean axioms.

### 22.1 Final `ValidWithdrawalExecutes` Verbatim in Full (`proofs/end-to-end/E2EValidWithdrawalExecutes.lean`)

`ValidWithdrawalExecutes` is a Lean `Prop` (never a Lean `axiom`) over five concrete Pool calls `(cInit cDep cCkpt cWdr cForged : TerminalCall Unit)` starting from `deployState := s0_devnetDeploy ks infra` at one fixed SHA-256 oracle `H0`. Every conjunct is a ground or existential statement about this single concrete lifecycle history; it contains zero universal quantifiers, zero `ProgReadsBounded` clauses, zero completeness rows, and zero soundness events.

```lean
def ValidWithdrawalExecutes
    (dc : DataCells) (lc : LamportCells)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (infra : VerifierInfraDeploy (mkPreGenesisKeys7 pool token system rows.bytesRow))
    (envOf : (Bytes → State) → Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (H0 : Bytes → State)
    (cInit cDep cCkpt cWdr cForged : TerminalCall Unit) : Prop :=
  let ks := mkPreGenesisKeys7 pool token system rows.bytesRow
  let deployState := s0_devnetDeploy ks infra
  let runner := devnetExecRunner infra rows.unsigned rows.signed rows.verifier
    rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf
  let step0 := stepTx pool runner deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H0, []⟩
  let step1 := stepTx pool runner step0.2 ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H0, []⟩
  let step2 := stepTx pool runner step1.2 ⟨.terminal cCkpt, (ShaCall.terminal cCkpt).run dc lc H0, []⟩
  let step3 := stepTx pool runner step2.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H0, []⟩
  let step4 := stepTx pool runner step3.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H0, []⟩
  -- 1–4. Round 0 (`AS8I` pool initialization on `pool` / `ks.master`; `DEVNET-HVZK.md` §4.2 `pool-init`):
  cInit.pool = pool ∧
  cInit.data.val.take 4 = magicAS8I_cond ∧
  (∃ mInitAcc, Slice.index_usize cInit.accounts 0#usize = .ok mInitAcc ∧ mInitAcc.key = ks.master) ∧
  (∃ logInit, processTraceAt7S solanaSpec (envOf H0 cInit.data) pool cInit.accounts cInit.data [] = .ok (.Ok (), logInit)) ∧
  -- 5–7. Round 1 (`AS8D` native-SOL deposit on `pool`; `DEVNET-HVZK.md` §3, `DEVNET.md` LiteSVM):
  cDep.pool = pool ∧
  cDep.data.val.take 4 = magicAS8D_cond ∧
  (∃ logDep, processTraceAt7S solanaSpec (envOf H0 cDep.data) pool cDep.accounts cDep.data [] = .ok (.Ok (), logDep)) ∧
  -- 8–10. Round 2 (`AS8C` checkpoint 0 creation on `pool`; `DEVNET-HVZK.md` §4.2 `checkpoint 0`):
  cCkpt.pool = pool ∧
  cCkpt.data.val.take 4 = magicAS8C_cond ∧
  (∃ logCkpt, processTraceAt7S solanaSpec (envOf H0 cCkpt.data) pool cCkpt.accounts cCkpt.data [] = .ok (.Ok (), logCkpt)) ∧
  -- 11. Post-`AS8I`/`AS8D`/`AS8C` native vault initialized and funded above rent, and proof buffers still uninitialized:
  (NativeVaultShape pool (step2.2 ks.vault) ∧
   890880 ≤ (step2.2 ks.vault).copied_lamports.val ∧
   (step2.2 infra.proofKey).copied_owner = system ∧
   (step2.2 infra.proofKey).copied_data = emptyVec5 ∧
   (step2.2 infra.forgedProofKey).copied_owner = system ∧
   (step2.2 infra.forgedProofKey).copied_data = emptyVec5) ∧
  -- 12–17. Round 4 (valid native-SOL `ASQ8` withdrawal at fixed oracle `H0`; `DEVNET.md` 14 Dec 2026 8/8 matrix payments):
  cWdr.pool = pool ∧
  hasTerminalMagic cWdr.data ∧
  (∃ mWdrAcc, Slice.index_usize cWdr.accounts 0#usize = .ok mWdrAcc ∧ mWdrAcc.key = ks.master) ∧
  IsNativeVaultWithdrawal9 pool ks.vault cWdr ∧
  (∃ logWdr, processTraceAt7S solanaSpec (envOf H0 cWdr.data) pool cWdr.accounts cWdr.data [] = .ok (.Ok (), logWdr)) ∧
  terminalCallSucceeded pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true ∧
  -- 18. Round 5 (concrete-history `AccountInfo.data` cell alignment for the post-payout 208-byte marker in `step4.2`;
  --     ZERO `ProgReadsBounded`, ZERO universal quantifiers):
  (∃ (inputsWdr : pair_forest.TerminalInputsV1) (is_nativeWdr : Bool)
     (layoutWdr : pair_forest.PairForestSpendLayoutV1)
     (maWdr : solana_account_info.AccountInfo)
     (postMarkerCell : AspisX2.alloc.rc.Rc (AspisX2.core.cell.RefCell (Slice U8))),
    pair_forest.load_terminal_inputs_v1 pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr) ∧
    vault.is_native_sol_identity_v1 inputsWdr.master.identity = .ok is_nativeWdr ∧
    pair_forest.plan_pair_forest_spend_layout_v1 pool cWdr.accounts
      inputsWdr.lane inputsWdr.withdrawal inputsWdr.has_fee is_nativeWdr inputsWdr.hints = .ok (.Ok layoutWdr) ∧
    Slice.index_usize cWdr.accounts layoutWdr.marker_index = .ok maWdr ∧
    (cellBytes1 ∘ dc) postMarkerCell = (step4.2 maWdr.key).copied_data.deref) ∧
  -- 19. Round 6 (B12-2: concrete fresh-nullifier, unoccupied-marker `"ASQ8"` call `cForged` on post-payout
  --     state `step4.2` that passes `prepareTrace32Reads` at `H0` to reach the verifier CPI while carrying
  --     the Round-3 uploaded `forgedProof55815` buffer from `step3.2`; ZERO universal quantifiers):
  (cForged.pool = pool ∧
   hasTerminalMagic cForged.data ∧
   ∃ (inputsWdr : pair_forest.TerminalInputsV1) (nWdr : NullifierWords)
     (is_nativeWdr : Bool) (layoutWdr : pair_forest.PairForestSpendLayoutV1)
     (maWdr : solana_account_info.AccountInfo)
     (inputsF : pair_forest.TerminalInputsV1) (nF : NullifierWords)
     (is_nativeF : Bool) (layoutF : pair_forest.PairForestSpendLayoutV1)
     (freshMarkerAcc forgedProofAcc : solana_account_info.AccountInfo)
     (readyF : nullifier.PlannedPairForestNullifierMarkerV1)
     (wpF fpF : Option pair_forest.TerminalWithdrawalPlanV1)
     (crF : Option Usize) (rtF : Unit) (lF : List (Entry32 Unit)),
     pair_forest.load_terminal_inputs_v1 pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr) ∧
     aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
       inputsWdr.request.public = .ok nWdr ∧
     vault.is_native_sol_identity_v1 inputsWdr.master.identity = .ok is_nativeWdr ∧
     pair_forest.plan_pair_forest_spend_layout_v1 pool cWdr.accounts
       inputsWdr.lane inputsWdr.withdrawal inputsWdr.has_fee is_nativeWdr inputsWdr.hints = .ok (.Ok layoutWdr) ∧
     Slice.index_usize cWdr.accounts layoutWdr.marker_index = .ok maWdr ∧
     pair_forest.load_terminal_inputs_v1 pool cForged.accounts cForged.data = .ok (.Ok inputsF) ∧
     aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
       inputsF.request.public = .ok nF ∧
     nF ≠ nWdr ∧
     vault.is_native_sol_identity_v1 inputsF.master.identity = .ok is_nativeF ∧
     pair_forest.plan_pair_forest_spend_layout_v1 pool cForged.accounts
       inputsF.lane inputsF.withdrawal inputsF.has_fee is_nativeF inputsF.hints = .ok (.Ok layoutF) ∧
     Slice.index_usize cForged.accounts layoutF.marker_index = .ok freshMarkerAcc ∧
     freshMarkerAcc.key ≠ maWdr.key ∧
     (step4.2 freshMarkerAcc.key).copied_owner = system ∧
     (step4.2 freshMarkerAcc.key).copied_data = emptyVec5 ∧
     (cellBytes1 ∘ dc) freshMarkerAcc.data = (step4.2 freshMarkerAcc.key).copied_data.deref ∧
     outcome (sharedDigest H0) (prepareTrace32Reads solana pool cForged.accounts inputsF cForged.rent () []) =
       .ok ((.Ok (layoutF, readyF, wpF, fpF, crF), rtF), lF) ∧
     Slice.index_usize cForged.accounts layoutF.proof_index = .ok forgedProofAcc ∧
     forgedProofAcc.key = infra.forgedProofKey ∧
     forgedProofAcc.owner = infra.proofOwner ∧
     (cellBytes1 ∘ dc) forgedProofAcc.data = (step3.2 infra.forgedProofKey).copied_data.deref)
```

### 22.2 Complete 19-Conjunct Evidence Table for `ValidWithdrawalExecutes`

| # | Conjunct | Quantifier shape | Devnet / LiteSVM empirical evidence |
|---:|---|---|---|
| 1 | `cInit.pool = pool` | Ground equality | `build/proofs/devnet-hvzk-20261210/DEVNET-HVZK.md` §4.2: `pool-init` targets deployed Pool `FWWkFSxs9ZnbxLaqEmvCZYRRE9SZT9SJWV2tDADYr15t`. |
| 2 | `cInit.data.val.take 4 = magicAS8I_cond` | Ground equality | `DEVNET-HVZK.md` §4.2: `pool-init` instruction uses `"AS8I"` magic. |
| 3 | `∃ mInitAcc, cInit.accounts[0] = .ok mInitAcc ∧ mInitAcc.key = ks.master` | Concrete existential | `DEVNET-HVZK.md` §4.2: account 0 of `pool-init` is the native-SOL master `CuQyJ9rW79FXNDMhX4WxfcKNUYrhTK3viZEmKgn6i7dx`. |
| 4 | `∃ logInit, processTraceAt7S solanaSpec (envOf H0 cInit.data) pool cInit.accounts cInit.data [] = .ok (.Ok (), logInit)` | Concrete execution witness | `DEVNET-HVZK.md` §4.2: `pool-init` tx `3dv9oK8A...` succeeded on live devnet and local validator rehearsal. |
| 5 | `cDep.pool = pool` | Ground equality | `DEVNET-HVZK.md` §3: native deposit targets the deployed Pool program. |
| 6 | `cDep.data.val.take 4 = magicAS8D_cond` | Ground equality | `DEVNET-HVZK.md` §3: deposit instruction uses `"AS8D"` magic. |
| 7 | `∃ logDep, processTraceAt7S solanaSpec (envOf H0 cDep.data) pool cDep.accounts cDep.data [] = .ok (.Ok (), logDep)` | Concrete execution witness | `DEVNET-HVZK.md` §3 (`deposit 0.100 SOL`) and `docs/v2-128/DEVNET.md` LiteSVM `w24_lifecycle_negative` positive controls. |
| 8 | `cCkpt.pool = pool` | Ground equality | `DEVNET-HVZK.md` §4.2: checkpoint creation targets the deployed Pool program. |
| 9 | `cCkpt.data.val.take 4 = magicAS8C_cond` | Ground equality | `DEVNET-HVZK.md` §4.2: checkpoint creation uses `"AS8C"` magic. |
| 10 | `∃ logCkpt, processTraceAt7S solanaSpec (envOf H0 cCkpt.data) pool cCkpt.accounts cCkpt.data [] = .ok (.Ok (), logCkpt)` | Concrete execution witness | `DEVNET-HVZK.md` §4.2: `checkpoint 0` tx `33iBZy5v...` succeeded on live devnet. |
| 11 | `NativeVaultShape pool (step2.2 ks.vault) ∧ 890880 ≤ (step2.2 ks.vault).copied_lamports.val` plus `step2.2` leaves `proofKey` and `forgedProofKey` System-owned with `emptyVec5` | Concrete post-Round-2 state | `DEVNET-HVZK.md` §3: after `pool-init`, deposit, and `checkpoint 0`, the Pool-owned native vault holds `76,329,600` lamports (`≥ 890,880` rent exemption), while the Round-3 proof buffer accounts remain uninitialised before upload. |
| 12 | `cWdr.pool = pool` | Ground equality | `DEVNET.md` (14 Dec 2026 live devnet 4.5.0): SOL withdrawal targets the deployed Pool program. |
| 13 | `hasTerminalMagic cWdr.data` | Ground predicate | `DEVNET.md` (14 Dec 2026) and `DEVNET-HVZK.md` §3: native withdrawal uses `"ASQ8"` terminal magic. |
| 14 | `∃ mWdrAcc, cWdr.accounts[0] = .ok mWdrAcc ∧ mWdrAcc.key = ks.master` | Concrete existential | `DEVNET-HVZK.md` §3: account 0 of `"ASQ8"` withdrawal is the Pool master account. |
| 15 | `IsNativeVaultWithdrawal9 pool ks.vault cWdr` | Concrete-call predicate | `DEVNET.md` (14 Dec 2026): native SOL withdrawal debits the Pool native vault (fee 0 at 1,217,905 CU; fee 37 at 1,222,263 CU). |
| 16 | `∃ logWdr, processTraceAt7S solanaSpec (envOf H0 cWdr.data) pool cWdr.accounts cWdr.data [] = .ok (.Ok (), logWdr)` | Concrete execution witness | `DEVNET.md` (14 Dec 2026): 8/8 matrix payments settled in one Transaction V1 on live devnet and local Agave 4.4.2. |
| 17 | `terminalCallSucceeded pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true` | Ground equality at fixed `H0` | `DEVNET.md` (14 Dec 2026): verifier CPI returned accepted afterstate and the Pool settled the native SOL withdrawal at the real SHA-256 oracle `H0`. |
| 18 | Concrete existential for Round 5 (`inputsWdr, is_nativeWdr, layoutWdr, maWdr, postMarkerCell`): `load_terminal_inputs_v1`, `is_native_sol_identity_v1`, `plan_pair_forest_spend_layout_v1`, `accounts[marker_index] = .ok maWdr`, and `(cellBytes1 ∘ dc) postMarkerCell = (step4.2 maWdr.key).copied_data.deref` | Concrete existential (zero universal quantifiers, zero `ProgReadsBounded`) | `DEVNET.md` (14 Dec 2026): 12/12 on-chain negative/replay rejections and 40/40 LiteSVM `w24_lifecycle_negative`; Agave deserialises the post-payout 208-byte marker from `step4.2` into `AccountInfo.data`. |
| 19 | Concrete existential for Round 6 (`cForged` fresh nullifier `nF ≠ nWdr`, unoccupied System-owned 0-byte `freshMarkerAcc.key ≠ maWdr.key` passing `prepareTrace32Reads` at `H0`, and `forgedProofAcc.key = infra.forgedProofKey` reading Round-3 uploaded `forgedProof55815` from `step3.2`) | Concrete existential (zero universal quantifiers, zero `ProgReadsBounded`) | `DEVNET.md` (14 Dec 2026): 12/12 on-chain negative rejections and 40/40 LiteSVM `w24_lifecycle_negative`; a fresh-nullifier withdrawal passes Pool preparation and reaches the verifier CPI, where the verifier rejects the invalid proof. |

### 22.3 Explicit Headline Premise Report (`B12-1`)

Audit B12 Finding `B12-1` identified three universal hypotheses that had been left on the conditional examples or inside Conjunct 18: `ProgReadsBounded 1587`, the two `SourceStart` binders (`BoxArrayFromVec8 Lane12` and `hInitBody`), and B6's `StdRows3`. Inspecting the frozen headline statements shows that every one of these three arises directly from a universal hypothesis on the headline soundness theorems themselves, rather than from a non-vacuity construction gap.

1. **`ProgReadsBounded 1587` (removed completely from `ValidWithdrawalExecutes`; headline premise of `theoremB5_inMemory`, `theoremB6_unified`, `theoremB6_inMemory` only)**:
   - **Affected headline binders**: `theoremA4` and `theoremA5` do not require `ProgReadsBounded` anywhere; `nonvacuity_theoremA4_conditional` and `nonvacuity_theoremA5_conditional` contain zero `ProgReadsBounded` hypotheses. By contrast, `theoremB5_inMemory` (`E2ETheoremB5.lean:708–709`), `theoremB6_unified` (`E2ETheoremB6.lean:292–294`), and `theoremB6_inMemory` (`E2ETheoremB6.lean:562`) carry the universal headline premise `hC : ∀ i, inSupp i → OwnInClass (own ...) b ((fullDrvFn ...).project realKDF)`, which expands through `E2ETheoremB4Run.lean:614` (`progBindDriver (sc.canonicalProgram dc lc)`) into `ProgReadsBounded 1587 (toHonestProg (c.canonicalProgram dc lc))` on every loaded call `c` (`cWdr`, `cDbl`, `cForged`), where `ProgReadsBounded` quantifies over all oracle answers along every syntactic branch of the decision tree (`HonestCall.ProgReadsBounded`).
   - **Proved positive result**: `nodup_functional_bound_implies_progReadsBounded` (`E2EValidWithdrawalExecutes.lean`) proves that any `Program Bytes State α` whose functional evaluation `(eval H p).1` has length `≤ N` and pairwise-distinct query inputs (`Nodup`) for all `H` satisfies syntactic `ProgReadsBounded N (toHonestProg p)`. Applying this lemma, `prepareTrace32Reads_nodup_and_progReadsBounded_two` (`E2EConditionalDoubleSpend.lean`) proves unconditionally for every call that Pool preparation `oracleProgram (prepareTrace32Reads ...)` issues at most `2` pairwise-distinct SHA-256 queries (the delivery domain tag has byte 6 equal to `100#u8` and the marker-seed domain tag has byte 6 equal to `109#u8`) and satisfies both `ProgReadsBounded 2` and `ProgReadsBounded 1587`.
   - **Proved obstruction**: `loadedProgram_progReadsBounded_obstruction` (`E2EValidWithdrawalExecutes.lean`) proves that from a functional-oracle specification (`∀ H, eval H p = eval H p_clean`) alone, `ProgReadsBounded 1587` is mathematically unprovable when a program can repeat a query (`p_dead` matches `p_clean` on every functional oracle `H` yet has a dead non-functional branch of depth `2,000`). Because frozen `E2EPortHNightCanonicalCall.loadedProgram` (`E2EPortHNightCanonicalCall.lean:14–18`) is a `private def` built by `Classical.choose` over the functional specification `terminal_loaded_canonical_history` and `stage2Reads` can repeat queries on colliding oracles, `ProgReadsBounded 1587` cannot be derived for `cWdr.canonicalProgram dc lc` or `cForged.canonicalProgram dc lc` without modifying frozen `E2EPortHNightCanonicalCall.lean`. For `cDbl`, concrete preparation is proved `ProgReadsBounded 2`, and `cDbl.canonicalProgram dc lc` is blocked from inheriting that bound only because frozen `loadedProgram` is `private` and `TerminalCall.canonicalProgram_spec` does not export `select a = .stop _ → verifier = []`. Accordingly, `hWdrDepth`, `hDblDepth`, and `hForgedDepth` are removed from `ValidWithdrawalExecutes` and recorded explicitly as headline-driven binders on `nonvacuity_theoremB5_conditional` and `nonvacuity_theoremB6_conditional`.

2. **`BoxArrayFromVec8 Lane12` and `hInitBody` (headline premises of `theoremA5`, `theoremB6_unified`, `theoremB6_inMemory`)**:
   - **Affected headline binders**: `theoremA4` and `theoremB5_inMemory` do not carry `SourceStart`. `theoremA5` (`E2ETheoremA5.lean:191–195`), `theoremB6_unified` (`E2ETheoremB6.lean:261–266`), and `theoremB6_inMemory` (`E2ETheoremB6.lean:562`) carry `Nonempty (SourceStart ...)` directly as a headline premise, whose fields `boxFromVec : BoxArrayFromVec8 Lane12` and `hInitBody : ∀ initEnv ..., indexedBodyRows ...` are universally quantified statements.
   - **Proved obstruction**: `sourceStart_boxArray_and_initBody_obstruction` (`E2EValidWithdrawalExecutes.lean`) proves that neither universal field can be derived from the 13 December 2026 adopted runtime rows or concrete-history facts, because `alloc.vec.Vec.into_boxed_slice` and `BoxArray.try_from` are unconstrained opaque externals and `SignedCopyCpiReadbackRow32` / `CopyOwnerAndAccountFrame` do not constrain `invoke_signed_copy_owner_and_account_v1` writes to writable keys. Neither field is placed inside `ValidWithdrawalExecutes`; both remain explicit headline-premise binders only on `nonvacuity_theoremA5_conditional` and `nonvacuity_theoremB6_conditional`.

3. **`std : StdRows3` (required by headline premise `hreturned` of `theoremB5_inMemory`, `theoremB6_unified`, `theoremB6_inMemory`)**:
   - **Affected headline binders**: `theoremB5_inMemory` (`E2ETheoremB5.lean:694`), `theoremB6_unified` (`E2ETheoremB6.lean:278–279`), and `theoremB6_inMemory` (`E2ETheoremB6.lean:562`) carry the universal headline premise `hreturned : ∀ i, inSupp i → ∀ j, I3.CompileReturn32 ...`, which requires the translated Rust prover compilation routine (`compile_pool_v1_pair_forest_withdrawal_merged_c1_v1`) to return successfully across every key in `Phi_ideal`'s support.
   - **Proved obstruction**: `StdRows3.platform` is already proved unconditionally by `platformWord_holds`. The remaining three fields (`iterAll`, `iterAny`, `chunks16`) constrain three opaque `ProverAspis` Rust slice externals (`Iter::all`, `Iter::any`, `Slice::chunks`/`Chunks::next`) that do not appear among the 23 prover rows of `theoremB6_*`. `stdRows3_opaque_externals_obstruction` (`E2ETheoremB6ConditionalNonVacuity.lean`, `[propext, choice, Quot.sound]` only) proves that replacing any of those three opaque externals with `Result.fail .panic` refutes `RowsOver`. Because `hreturned` quantifies universally over all keys in `Phi_ideal`'s support, `StdRows3` is a headline-driven universal assumption rather than a concrete-history fact and is not placed inside `ValidWithdrawalExecutes`.

### 22.4 Before/After Audit B12 Disposition Table

| Audit ID | Finding in Section 21 (`e2e-conditional3`) | Disposition in `e2e-conditional4` | Status |
|---|---|---|---|
| **B12-1** | `ValidWithdrawalExecutes` Conjunct 18 contained `ProgReadsBounded 1587` (hiding universal quantification over oracle answers); `SourceStart` binders (`BoxArrayFromVec8 Lane12`, `hInitBody`) and B6's `StdRows3` remained on the conditional examples | **Before:** Conjunct 18 carried `ProgReadsBounded 1587` for `cWdr`, `cDbl`, `cForged`; headline-premise status of `ProgReadsBounded`, `SourceStart`, and `StdRows3` was not separated cleanly. **After:** `ProgReadsBounded 1587` is removed from `ValidWithdrawalExecutes` (strictly zero universal quantifiers remain) and disappears entirely from `E2ETheoremA5ConditionalNonVacuity.lean`. Concrete Pool preparation is proved `ProgReadsBounded 2` (`prepareTrace32Reads_nodup_and_progReadsBounded_two`), and all three headline-premise obstructions (`loadedProgram_progReadsBounded_obstruction`, `sourceStart_boxArray_and_initBody_obstruction`, `stdRows3_opaque_externals_obstruction`) are proved and reported with exact headline binders in §22.3. | **REPAIRED & HEADLINE PREMISES REPORTED** |
| **B12-2** | Round 6 `cForged` reused `cWdr`'s occupied 208-byte marker, so Pool preparation rejected `cForged` at `NullifierAlreadyConsumed` before reaching the verifier CPI (`AuditB12Indep` Probe D2) | **Repaired:** `ValidWithdrawalExecutes` now takes an explicit Round-6 call `cForged` (Conjunct 19) with a fresh nullifier `nF ≠ nWdr` and an unoccupied System-owned 0-byte marker `freshMarkerAcc.key ≠ maWdr.key` that passes `prepareTrace32Reads` at `H0` and `classify_nullifier_marker_account_v1` while referencing the Round-3 uploaded `forgedProof55815` buffer (`infra.forgedProofKey`). `forgedProof55815_verify_never_ok_any_digest` proves rejection of `forgedProof55815` across every `Digest32` (including `sdkDigest` for `solanaSpec`), and `forged_call_fresh_marker_reaches_cpi_and_rejected` (`E2EConditionalForgery.lean`) proves that `cForged` passes marker classification, reaches the verifier CPI, and is rejected under both `oracleSpec dc lc H` (for all `H`) and `processTraceAt7S solanaSpec` combined with adopted `OnReplies log (CpiReturnDataAttributionRow dc lc)`. | **REPAIRED (proved)** |
| **B12-3** | `ValidWithdrawalExecutes` remained an open conditional hypothesis rather than a fully proved concrete Lean execution | Covered by the 18 December 2026 owner decision adopting `ValidWithdrawalExecutes` as the single named concrete-history hypothesis for payout-branch non-vacuity, evidenced by devnet and LiteSVM logs (§22.2) and refutable in Lean (§22.5). | **OWNER-DECIDED (18 Dec 2026)** |
| **B12-4** | `mkConcreteVerifierInfraDeploy` used `ZeroKey35` for registry `pool`, `registry_program`, and `verifier_program`, failing `r1_pool_adapter.rs` cross-field checks, and used all-zero `proofData` and `verifierCkptData` | **Repaired:** `E2EConditionalV2Registry.lean` parameterises `mkConcreteRegV2Vec` and `mkConcreteEntryV2Vec` over non-zero pool, registry-program, and verifier-program keys with exact `AUDIT_POLICY_BINDING`, `PROFILE_BINDING`, `RELEASE_BINDING`, non-zero `loader_program`, immutable/unpaused registry, and active entry (`statement_version = 2#u8`), plus non-zero `concreteProofVec` (56,503 B, Variant::S2 tag `2#u8`), non-zero `concreteVerifierCkptVec` (1,768 B), and non-zero `concreteForgedProofVec`. `mkConcreteVerifierInfraDeploy_adapter_crossfield_checks` (`E2EValidWithdrawalExecutes.lean`) proves every non-PDA cross-field check of `r1_pool_adapter.rs` against `ks.master`, `infra.registryProgram`, and `infra.verifierProgram`, alongside non-zero proof and checkpoint payloads. | **REPAIRED (proved)** |
| **B12-5** | `devnetExecRunner` committed any `.direct` call with `ix.program_id = infra.proofOwner` unconditionally, and `Phi_real := Phi_ideal` in B5/B6 was undocumented | **Repaired:** `devnetExecRunner` gates `.direct` commits on `validProofUploadCall`, requiring `ix.program_id = infra.proofOwner`, exact `"ASPU"` magic (`uploadProofsMagic`), exact writable account metas (`uploadProofsMetas infra`), empty `infos`, and uninitialised System-owned `emptyVec5` pre-state for both `infra.proofKey` and `infra.forgedProofKey`. `devnetExecRunner_direct_rejects_malformed_and_replay` proves that malformed data targeting `infra.proofOwner` and duplicate upload replays after Round 3 both fail (`committed = false`, fee debited). Docstrings on `nonvacuity_theoremB5_conditional` and `nonvacuity_theoremB6_conditional` explicitly record `Phi_real := Phi_ideal` (with `epsPrf := 0`) as a modelling choice for the conditional non-vacuity example so `HKDFKeyIndependence` holds vacuously for the example, rather than a claim about real HKDF-SHA256. | **REPAIRED (proved & documented)** |

### 22.5 Audit B6–B12 Probe Verification (`proofs/end-to-end/audit/AuditConditionalProbes.lean`)

Every Audit B6–B12 probe was rerun against the repaired `e2e-conditional4` modules with zero `False` derivable and zero `sorryAx`:

| Probe | Theorem in `AuditConditionalProbes.lean` | Verified result |
|---|---|---|
| **Probe A1 (Refutability of `ValidWithdrawalExecutes`)** | `probe_B12_A1_malformed_asq8_refutes_validWithdrawalExecutes` & `validWithdrawalExecutes_refutable` | **Proved** (80 axioms): a 1-account, 4-byte `"ASQ8"` call fails both `terminalCallSucceeded` and `processTraceAt7S solanaSpec` and refutes `ValidWithdrawalExecutes`; `[0,0,0,0]` magic also refutes `ValidWithdrawalExecutes`, confirming no `False` is derivable. |
| **Probe A2 & B12-4 (Deploy state & adapter cross-field checks)** | `probe_B12_A2_deployState_and_adapter_crossfield_checks` | **Proved** (9 axioms): `mkConcreteVerifierInfraDeploy` satisfies `PreInitClean`, `¬ PoolTreeStateInv`, full 7-round mainnet rent (`118,297,080 ≤ 1,000,000,000`), blocks Pool-only sizes `{0, 192, 384, 768, 8256}`, decodes under both `AspisX1` and `AspisX2`, passes all non-PDA `r1_pool_adapter.rs` cross-field checks (`master`, `registryProgram`, `verifierProgram`, `AUDIT_POLICY_BINDING`, `PROFILE_BINDING`, `RELEASE_BINDING`, immutable, unpaused, active), and holds non-zero `proofData` (`≠ replicate 56503 0`) and `verifierCkptData` (`≠ replicate 1768 0`). |
| **Probe B & B12-5 (Devnet ordering & gated upload)** | `probe_B12_B_devnetDeploy_and_gated_upload_rejects_malformed_and_replay` | **Proved** (80 axioms): `ks.vault`, `proofKey`, and `forgedProofKey` start System-owned with `0` lamports and `0` bytes; Round-3 `uploadProofsCall` commits only under `validProofUploadCall`, populates both 56,503 B buffers, preserves `ks.vault`, and satisfies `ProgReadsBounded 0`; non-upload `.direct` calls, malformed calls targeting `infra.proofOwner`, and replayed uploads after Round 3 are all rejected (`committed = false`). |
| **Probe B12-1 (`ProgReadsBounded` & obstructions)** | `probe_B12_1_progReadsBounded_and_obstructions` | **Proved** (38 axioms): concrete Pool preparation satisfies `ProgReadsBounded 2` and `ProgReadsBounded 1587` unconditionally; `loadedProgram_progReadsBounded_obstruction` and `stdRows3_opaque_externals_obstruction` confirm the exact headline-premise obstructions. |
| **Probe E (`H0` in B6 `unifiedSeedMass` support)** | `probe_B12_E_H0_in_B6_seedLaw_and_unifiedSeedMass_support` | **Proved** (3 axioms: `[propext, choice, Quot.sound]`): strictly positive mass for `H0` in `campaignMass`, every per-index `uploadSeedLaw`, and `unifiedSeedMass`. |
| **Probes C, D (B12-2), F (208-byte `cDbl`, fresh-marker CPI-reaching `cForged`, B6–B9 invariants)** | `probe_auditB6_to_B12_battery_conditional` | **Proved** (89 axioms): takes `ValidWithdrawalExecutes` plus adopted Round-4 rows; Round 5 `cDbl` passes the 208-byte length guard and returns `NullifierAlreadyConsumed`; Round 6 `cForged` has fresh nullifier `nF ≠ nWdr` and unoccupied marker `freshMarkerAcc.key ≠ maWdr.key` passing `classify_nullifier_marker_account_v1`, carries `forgedProof55815`, fails `verify_unobserved` across every `Digest32`, and is rejected under both `oracleSpec dc lc H` (all `H`) and `processTraceAt7S solanaSpec` + adopted `OnReplies log (CpiReturnDataAttributionRow dc lc)`; 16 distinct `attKdfPoint9`, distinct magics, post-`AS8C` checkpoint `[0]`, and strict query lower bounds (`realisticOwnQ9 - 1`, `Within 15`) all hold. |

### 22.6 Single-File Capped Compile Receipts and Headline `#print axioms` Audit (18 December 2026)

Every modified module compiled singly with `lake env lean -j3 -M7000` inside a dedicated Linux x86_64 cgroup scope (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `swaps=0`) against the pinned objects of base revision `0f68da8702c` on the frozen HVZK release pin `1b85fbcc301` (`E2EConditionalLayoutBridge.lean` was unchanged at SHA-256 `1fdccc3f2b2cc280`). Every target exited with code 0, zero warnings, zero errors, and zero forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`).

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | SHA-256 (prefix 16) | `#print axioms` summary |
|---|---:|---:|---:|---:|---|---|
| `E2EConditionalForgeryProof` | 0 | 2.99 | 4,481,544 | 0 | `0016d53012b549aa` | `forgedProof55815_verify_never_ok_any_digest` (8), `forgedProof55815_verify_never_ok` (8), `forgedProof55815_verify_never_ok_solana` (8): 0 `sorryAx`, 0 `ofReduceBool` |
| `E2EConditionalV2Registry` | 0 | 2.68 | 4,715,328 | 0 | `167c41fb3cb995a1` | `mkConcreteRegV2_decode_x2` (3), `mkConcreteRegV2_decode_x1` (3), `mkConcreteEntryV2_decode_x2` (3), `mkConcreteEntryV2_decode_x1` (3), `expectedRegEntryV2_adapter_checks` (3), `concreteProofVec_nonzero` (3), `concreteVerifierCkptVec_nonzero` (3): `[propext, choice, Quot.sound]` only |
| `E2EValidWithdrawalExecutes` | 0 | 5.49 | 6,493,724 | 0 | `24a95ab09b380f11` | `verifierInfraDeploy_inhabited` (6), `mkConcreteVerifierInfraDeploy_adapter_crossfield_checks` (6), `s0_devnetDeploy_has_registry_and_blocks_pool_only_sizes` (4), `devnetExecRunner_direct_rejects_malformed_and_replay` (62), `nodup_functional_bound_implies_progReadsBounded` (3), `loadedProgram_progReadsBounded_obstruction` (2), `sourceStart_boxArray_and_initBody_obstruction` (10), `validWithdrawalExecutes_refutable` (80): 0 `sorryAx`, 0 `ofReduceBool` |
| `E2EConditionalDoubleSpend` | 0 | 7.53 | 6,468,264 | 0 | `9fa7dfd2a0a24fc8` | `occupied_208_marker_classify_rejects_past_len_guard` (12), `unconditional_nonvacuity_init_deposit_ckpt_and_rejections` (15), `prepareTrace32Reads_nodup_and_progReadsBounded_two` (38): 0 `sorryAx`, 0 `ofReduceBool` |
| `E2EConditionalForgery` | 0 | 4.32 | 6,454,980 | 0 | `ba93b8af0606c4f3` | `forged_call_solanaSpec_rejected` (89), `forged_call_fresh_marker_reaches_cpi_and_rejected` (89): 0 `sorryAx`, 0 `ofReduceBool` |
| `E2ETheoremA5ConditionalNonVacuity` | 0 | 13.46 | 6,572,836 | 0 | `96e2ae9d0511d33f` | `nonvacuity_theoremA4_conditional` (89), `nonvacuity_theoremA5_conditional` (89), `theoremA5` (89): 0 `ProgReadsBounded`, 0 completeness rows, 0 `ValidWithdrawalExecutes`, 0 `sorryAx`, 0 `ofReduceBool` |
| `E2ETheoremB6ConditionalNonVacuity` | 0 | 15.69 | 6,663,076 | 0 | `d32f3cb8d488a5e7` | `uploadSeedLaw_H0_pos` (3), `unifiedSeedMass_H0_pos` (3), `stdRows3_opaque_externals_obstruction` (3), `nonvacuity_theoremB5_conditional` (114), `nonvacuity_theoremB6_conditional` (114), `theoremB6_inMemory` (114), `theoremB6_unified` (114): 0 completeness rows, 0 `ValidWithdrawalExecutes`, 0 `sorryAx`, 0 `ofReduceBool` |
| `audit/AuditConditionalProbes` | 0 | 6.39 | 6,471,256 | 0 | `469be0ba946b4a54` | `probe_B12_A1` (80), `probe_B12_A2` (9), `probe_B12_B` (80), `probe_B12_1` (38), `probe_B12_E` (3), `probe_auditB6_to_B12_battery_conditional` (89), plus headline `#print axioms` audit below |

**Headline soundness `#print axioms` audit (`audit/AuditConditionalProbes.lean`)**:

- `AspisE2E.TheoremA.theoremA4`: 89 axioms (`propext`, `choice`, `Quot.sound`, and 86 frozen Aeneas/Rust opaque externals); zero `ValidWithdrawalExecutes`, zero completeness rows, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `SameHashBytes`, zero `ClaimsBoxOK`.
- `AspisE2E.TheoremA.theoremA5`: 89 axioms (identical closure to `theoremA4`); zero `ValidWithdrawalExecutes`, zero completeness rows, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `SameHashBytes`, zero `ClaimsBoxOK`.
- `AspisE2E.TheoremB5.theoremB5_inMemory`: 114 axioms (`propext`, `choice`, `Quot.sound`, and 111 frozen Aeneas/Rust opaque externals); zero `ValidWithdrawalExecutes`, zero completeness rows, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `SameHashBytes`, zero `ClaimsBoxOK`.
- `AspisE2E.TheoremB6.theoremB6_unified`: 114 axioms (identical closure to `theoremB5_inMemory`); zero `ValidWithdrawalExecutes`, zero completeness rows, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `SameHashBytes`, zero `ClaimsBoxOK`.
- `AspisE2E.TheoremB6.theoremB6_inMemory`: 114 axioms (identical closure to `theoremB6_unified`); zero `ValidWithdrawalExecutes`, zero completeness rows, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `SameHashBytes`, zero `ClaimsBoxOK`.


---

## 23. Resolution of Unadopted Headline Premises V1, V2, and V7 (`AUDIT-B13` §1.4, Branch `e2e-premises`; B14-1/B14-2 Corrections Applied in Section 24)

> **Correction (Audit B14 & Section 24, 19 December 2026):** `theoremA5` carries zero unadopted `(v)` premises (V1, V2, and `SourceStartClean` passed Audit B14), and V7 (`cappedCanonicalProgram` / `toOwnDriver6`) is constructively proved. For `theoremB6_unified` and `theoremB6_inMemory`, V3–V6 are **not** discharged: `FwalletAllocAbort` and `rngCapAllocAbort` branch on the global proposition `ProverAllocAvailable`, leaving an unadopted `(v)` hidden condition (`AUDIT-B14.md` finding B14-1). Per-call allocation-abort restatement on the frozen `1b85fbcc301` pin is formally obstructed (`E2ETheoremB6AllocObstruction.lean`, Section 24.1). Adoption-citation inaccuracies in §23.3 (`AUDIT-B14.md` finding B14-2) are corrected below and in Section 24.3.

Status: **PARTIAL PASS (Audit B14) — `theoremA5` HAS ZERO UNADOPTED `(v)` PREMISES; `theoremB6_*` RETAIN HIDDEN `(v)` `ProverAllocAvailable` (SEE SECTION 24)**. All six new or modified Lean modules on branch `e2e-premises` (branched from `e2e-sound` `a91c09e3b55`) compiled individually on the dedicated Linux build host (`-j3`, `-M7000`, inside a cgroup scope with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `swaps=0`) against the pinned objects of `a91c09e3b55` on the frozen HVZK release pin `1b85fbcc301`. Every target exited with code 0, zero swaps, and zero forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `ValidWithdrawal*`, `Completeness*`, `SameHashBytes`, `ClaimsBoxOK`).

### 23.1 Summary of V1–V7 Dispositions (Owner Decisions of 19 December 2026)

| `AUDIT-B13` Item | Before (`a91c09e3b55`) | After (`e2e-premises`) | Category after |
|---|---|---|---|
| **V1** (`SourceStart.boxFromVec`) | Unadopted `BoxArrayFromVec8 Lane12` inside `SourceStart` on `theoremA5`, `theoremB6_unified`, `theoremB6_inMemory`. | Replaced by narrow stdlib value-preservation row `StdBoxArrayFromVec8Preserve AspisRefine.BorrowFix12.Lane12` (`proofs/end-to-end/E2EAdoptedRows20261219.lean:93-96`, **owner adopted 19 Dec 2026**; Rust citations `alloc/src/vec/mod.rs` `into_boxed_slice` and `alloc/src/boxed/convert.rs` `TryFrom`; value preservation only, no success claim; consistency model `stdBoxArrayFromVec8Preserve_sat`, refutation `stdBoxArrayFromVec8Preserve_refutable`). Removed from `SourceStartClean`. | **(i)** Adopted 19 Dec 2026 |
| **V2** (`SourceStart.hInitBody`) | Unadopted `indexedBodyRows` execution-correspondence + `Execution21` child-tree hypothesis inside `SourceStart` on all three headline theorems. | Replaced by `SignedCopyOwnerAndAccountReadbackRow32` on committed Pool `AS8I` root calls (`proofs/end-to-end/E2EAdoptedRows20261219.lean:225-231`, **owner adopted 19 Dec 2026**, mirroring 14 Dec `SignedCopyCpiReadbackRow32`; Agave `program-runtime/src/invoke_context.rs` and `programs/aspis-pool/src/account_write.rs:168-191`; consistency model `signedCopyOwnerAndAccountReadbackRow32_sat`, refutation `signedCopyOwnerAndAccountReadbackRow32_refutable`). `ProducerReadbackFor IndexedInitCopyRecord` and `InitializeCreatedCopyFaithful` are derived directly from it (`producerReadbackFor_indexedInitCopyRecord_of_readbackRow32`, `source_sequence_of_adopted_20261219`, `pathLedger_of_deployed_history_clean`), removing `hInitBody` completely (`SourceStartClean`). | **(i)** Adopted 19 Dec 2026; `hInitBody` **removed** |
| **V3** (`reserve72`), **V4** (`hAlloc57`), **V5** (`halloc`), **V6** (`havail8`) | Four unadopted host-RAM `Vec::try_reserve_exact` allocation-success premises on `theoremB6_unified` and `theoremB6_inMemory`. | **Not adopted — removed completely as premises.** `theoremB6_unified` and `theoremB6_inMemory` are restated using `FwalletAllocAbort` and `rngCapAllocAbort` (`proofs/end-to-end/E2ETheoremB6AbortCapped.lean:861-886`): when `ProverAllocAvailable` fails, the honest client prover aborts cleanly, returns `none` (publishing no proof), and leaves the nonce store unchanged. `honestWalletStepContract_of_allocAbort` discharges the per-call step contract without allocation-success assumptions (using `ManySpend.NativeProvenance.guarded_entry` in the abort branch, where `truncateReply 0 = none` and `nextAvailState ioNext 0 = id`). Both `b5ExactBound` and `b5D4Bound` hold **unchanged** (`honest_note_theft_b6_bounded`, `e2e_pool_honest_note_theft6_imp_contract`). | **Removed** (0 premises; exact bounds unchanged) |
| **V7** (`ProgReadsBounded 1587` on frozen `loadedProgram` inside `hC : OwnInClass`) | `UnifiedAdversary4.toOwnDriver4` invoked frozen `sc.canonicalProgram dc lc`, whose `loadedProgram` used `Classical.choose` over functional `Realizes`, obstructing syntactic `ProgReadsBounded 1587`. | **Proved constructively in Lean.** `capProg` (`proofs/end-to-end/E2ETheoremB6AbortCapped.lean:143-224`) fuel-caps `sc.canonicalProgram dc lc` at `1587` SHA-256 reads (`cappedCanonicalProgram dc lc sc`), proving both unconditional syntactic depth `cappedCanonicalProgram_progReadsBounded : ProgReadsBounded 1587 (toHonestProg (cappedCanonicalProgram dc lc sc))` and exact functional-oracle equality `cappedCanonicalProgram_eval_eq : eval H (cappedCanonicalProgram dc lc sc) = eval H (sc.canonicalProgram dc lc)` for every oracle `H`. `theoremB6_unified` and `theoremB6_inMemory` now project through `toOwnDriver6` (`driver4_sha_budget_le_of_toOwnDriver6`), discharging V7 without editing frozen `E2EPortHNightCanonicalCall.lean` and eliminating `hWdrDepth`/`hDblDepth`/`hForgedDepth` from `nonvacuity_theoremB6_conditional`. | **Proved** (`hC` is now purely **(iv)**) |

Frozen upstream modules (`E2EPortHNightCanonicalCall.lean`, `E2EHarvestMasterSequence.lean`, `E2EHarvestIndexedBody.lean`, `E2ETheoremA4.lean`, `E2ETheoremB4*.lean`, `E2ETheoremB5*.lean`) are unchanged; all six changes live cleanly at the leaf layer (`E2EAdoptedRows20261219.lean`, `E2ETheoremA5.lean`, `E2ETheoremB6AbortCapped.lean`, `E2ETheoremB6.lean`, `E2ETheoremA5ConditionalNonVacuity.lean`, `E2ETheoremB6ConditionalNonVacuity.lean`).

---

### 23.2 Exact Before / After Full Statements of the Three Headline Theorems

#### 23.2.1 `AspisE2E.TheoremA.theoremA5` (`proofs/end-to-end/E2ETheoremA5.lean:131-272`)

- **Before (`a91c09e3b55`)**: `TheoremA5Statement` (`E2ETheoremA5.lean:136-243`, verbatim in `AUDIT-B13.md` §1.1.1) took `ContractReserve` followed by `1 ≤ nCamp → 1 ≤ k → ... → SignedCopyCpiReadbackRow32 → (∀ H, ∃ pre initTx rest, fullTs H = pre ++ initTx :: rest ∧ Nonempty (SourceStart ... initTx)) → ...` and concluded universal `Reached.PathLedger` from `SourceStart ... initTx`, where `SourceStart` bundled unadopted `boxFromVec : BoxArrayFromVec8 Lane12` (V1) and unadopted `hInitBody` (`indexedBodyRows`, V2).
- **After (`e2e-premises`, verbatim)**:

```lean
def TheoremA5Statement {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (nPre nCamp : Nat) (state : S) (padding : EntryContext)
    (Q k : Nat)
    (pool token system master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (deployState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (natives : List NativeVaultSpec)
    (Q_P_ext : Nat)
    (g : Bytes → State) : Prop :=
  let driver := canonicalShaCampaign dc lc select step (nPre + nCamp) state []
  let contexts := receiptContexts (R := Unit) dc lc padding
  let adv := replayAdversary (project driver contexts) padding
  let fullProject := campaignTxLog pool runner deployState
  let campProject := fun stream => (campaignTxLog pool runner deployState stream).drop nPre
  let fullTs := fun H => visibleTransactions fullProject (eval H driver).2
  let campTxs := fun H => visibleTransactions campProject (eval H driver).2
  let initialState := fun H =>
    campaignFinalState pool runner deployState (((eval H driver).2.map ShaFrame.visible).take nPre)
  let after := fun H =>
    campaignFinalState pool runner deployState ((eval H driver).2.map ShaFrame.visible)
  let Q_P_tot := Q_P_ext + f1CollisionAllowance nPre nCamp
  AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact →
  StdBoxArrayFromVec8Preserve AspisRefine.BorrowFix12.Lane12 →
  1 ≤ nCamp →
  1 ≤ k →
  (∀ H, (eval H driver).1.length ≤ Q) →
  (∀ H, ((eval H driver).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ k) →
  (∀ H, ∀ t ∈ fullTs H, AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports natives
    rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H) t) →
  (∀ H, ∀ t ∈ campTxs H, t.1.committed = true →
    PreprocessFeePayerOwnerRow system t.1) →
  (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    AgaveExecutesPoolEntrypointRow pool (rootEnv H r) r) →
  (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
    ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
      OnReplies log (CpiReturnDataAttributionRow dc lc)) →
  (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
    ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
      SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost r.pre log) →
  (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
    ix.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8] →
    ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
      SignedCopyOwnerAndAccountReadbackRow32 rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost r.pre log) →
  (∀ H, ∃ pre initTx rest, fullTs H = pre ++ initTx :: rest ∧
    Nonempty (SourceStartClean pool master masterBytes initTx)) →
  (∀ nv ∈ natives, 0 < nv.rentMin) →
  (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (initialState H nv.vaultKey) ∧
    nv.rentMin ≤ (initialState H nv.vaultKey).copied_lamports.val) →
  Bounded.CollisionBound (campaignMassPair (domV D d adv k) g)
    NotePreimage.commit 3 Q_P_ext (f1CollisionAllowance nPre nCamp)
    (f1CollisionStrategy D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports fullTs nPre nCamp) →
  (∀ H, ∀ m : solana_pubkey.Pubkey,
    (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (fullTs H)).Nodup) ∧
  (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
    nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
  (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ env ix accounts sg b a ok body log,
      r = .call ix accounts sg b a ok body → ix.program_id = pool →
      processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
      OnReplies log (fun _ infos' _ =>
        (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
        (AspisE2E.ReleaseIds.ReturnedIds →
          AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
          AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId))) ∧
  campaignMass (domV D d adv k) g
    (TheoremA3Bad D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs natives) ≤
    ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
    BinCombinedMerkleCollision.kappa (Q + k * 1111) +
    epsP2Coll Q_P_tot ∧
  campaignMass (domV D d adv k) g
    (TheoremA3Bad D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs natives) ≤
    ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
    epsP2Coll Q_P_tot ∧
  (∀ H, ∃ pre initTx rest, fullTs H = pre ++ initTx :: rest ∧
    Nonempty { L : Reached.PathLedger D d adv k dc lc cellBytes1 pool token system
        (cellBytes1 ∘ dc) cellLamports H //
      L.master = master ∧ L.masterBytes = masterBytes ∧ L.initTx = initTx ∧ L.rest = rest }) ∧
  (∀ H (m : solana_pubkey.Pubkey) (mB : Array U8 32#usize)
      (pre : List ObservedTransaction13) (initTx : ObservedTransaction13) (rest : List ObservedTransaction13),
    fullTs H = pre ++ initTx :: rest →
    SourceStartClean pool m mB initTx →
    Nonempty { L : Reached.PathLedger D d adv k dc lc cellBytes1 pool token system
        (cellBytes1 ∘ dc) cellLamports H //
      L.master = m ∧ L.masterBytes = mB ∧ L.initTx = initTx ∧ L.rest = rest })

theorem theoremA5 ... : TheoremA5Statement ...
```

#### 23.2.2 `AspisE2E.TheoremB6.theoremB6_unified` and `theoremB6_inMemory` (`proofs/end-to-end/E2ETheoremB6.lean:194-836`)

- **Before (`a91c09e3b55`)**: `theoremB6_unified` (`E2ETheoremB6.lean:101-421`) and `theoremB6_inMemory` (`E2ETheoremB6.lean:486-571`, verbatim in `AUDIT-B13.md` §1.1.2–§1.1.3) carried:
  - `(reserve72 : I2.StdVecTryReserveExactRows72Success)`, `(hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)`, `(halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)`, `(havail8 : NativeAllocationSuccess Stage8AllocationRequirements)` (V3–V6);
  - `let fullDrv := fun i => (fullAdv i).toOwnDriver4 dc lc padding` (V7);
  - `let rngCap := rngCapOf5 avail` and `Fwallet` in `theftContractWin` / `poolTheftWin` (V3–V6);
  - `SourceStart` containing `boxFromVec` and `hInitBody` (V1, V2).
- **After (`e2e-premises`, verbatim)**:

```lean
theorem theoremB6_unified
    {Base I S_pre S_st UA W ViewAux Aux : Type}
    (NU : Nat)
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (pool token system master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (hBox8 : StdBoxArrayFromVec8Preserve AspisRefine.BorrowFix12.Lane12)
    (deployState : PhysicalAccountState)
    (natives : List NativeVaultSpec)
    (Phi_real : Law I) (baseLaw : Law Base)
    (mkI : Base × (Fin NU → Key) → I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (ownerOf : ∀ i : I, Fin (sched i).length → Fin NU)
    (key : I → Fin NU → Key)
    (extra : I → List (Key × Key))
    (nNotes : Nat)
    (view : Fin NU → I → ViewAux)
    (saltsOf : ViewAux → List Key)
    (planOf : ViewAux → Key → PreparedWalletPlan)
    (aux : I → Aux)
    (preSelect : I → S_pre → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit))
    (preStep : I → S_pre → (c : ShaCall Unit) → c.Answer → S_pre)
    (sPre0 : I → S_pre)
    (nPre nCamp : Nat) (padding : EntryContext)
    (runner : I → CampaignValidatorRunner pool)
    (rootEnv : I → (Bytes → State) → Execution21 → InvocationSyscalls7)
    (stStore : StateOnlyMaskNonceStore S_st) (seen : S_st → Finset State)
    (availState : S_st → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (s0 : S_st) (hseen0 : (seen s0).card ≤ 2 ^ 80)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : I → Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (initHist simInitHist : AspisRR.History)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (AspisWideTower.WideExact × AspisWideTower.WideExact) →
      Option (CompPoly.CBivariate AspisWideTower.WideExact))
    (hok : InterpOK interp)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (ownDrv : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      AspisE2E.F2Morning.Driver.Script Bytes State (Reply WireI))
    (uadv : List TypedPublic → Aux → UnifiedAdversary4 W)
    (b : Budget) (dom : Finset Bytes) (outside : Bytes → State)
    (base program : I → Fin b.calls → State)
    (t Q_hkdf QA Q_P_adv Q_P_hon : Nat) :
    -- `fullDrv i := toOwnDriver6 dc lc padding (fullAdv i)` (V7 discharged)
    -- `rngCap := rngCapAllocAbort avail` (V3–V6 honest OOM abort)
    -- `FwalletAllocAbort` in `theftContractWin` and `poolTheftWin` (V3–V6 honest OOM abort)
    -- `SignedCopyOwnerAndAccountReadbackRow32` on committed Pool `AS8I` root calls (V2 adopted 19 Dec 2026)
    -- `SourceStartClean pool master masterBytes initTx` (zero `boxFromVec`, zero `hInitBody`)
    ... →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (fullTs i seeds rc H)).Nodup) ∧
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc, ∀ nv ∈ natives, ∀ H,
      NativeVaultShape pool (after i seeds rc H nv.vaultKey) ∧
      nv.rentMin ≤ (after i seeds rc H nv.vaultKey).copied_lamports.val) ∧
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true →
      ∀ r ∈ tx.1.instructions, ∀ env ix accounts sg b0 a0 ok body log,
        r = .call ix accounts sg b0 a0 ok body → ix.program_id = pool →
        processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (fun _ infos' _ =>
          (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
          (AspisE2E.ReleaseIds.ReturnedIds →
            AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
            AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId))) ∧
    badMass5 ≤ b5ExactBound NU Q kV Q_P_f1 QA Q_P_theft t Q_hkdf (seen s0).card b ∧
    (NU ≤ 2 ^ 20 → Q_P_theft ≤ 2 ^ 114 →
      badMass5 ≤ b5D4Bound NU Q kV Q_P_f1 QA Q_P_theft t Q_hkdf b) ∧
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H,
      ∃ pre initTx rest, fullTs i seeds rc H = pre ++ initTx :: rest ∧
        Nonempty { L : Reached.PathLedger D d0 (adv i seeds rc) kV dc lc cellBytes1
            pool token system (cellBytes1 ∘ dc) cellLamports H //
          L.master = master ∧ L.masterBytes = masterBytes ∧ L.initTx = initTx ∧ L.rest = rest }) ∧
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H
        (m : solana_pubkey.Pubkey) (mB : Array U8 32#usize)
        (pre : List ObservedTransaction13) (initTx : ObservedTransaction13) (rest : List ObservedTransaction13),
      fullTs i seeds rc H = pre ++ initTx :: rest →
      SourceStartClean pool m mB initTx →
      Nonempty { L : Reached.PathLedger D d0 (adv i seeds rc) kV dc lc cellBytes1
          pool token system (cellBytes1 ∘ dc) cellLamports H //
        L.master = m ∧ L.masterBytes = mB ∧ L.initTx = initTx ∧ L.rest = rest })

abbrev theoremB6_inMemory ... :=
  theoremB6_unified ... inMemoryPairKeyStore pairStoreSeen
    (fun _ => ()) (fun _ => true) (fun _ => ())
    inMemoryPairKeyStore_contractLive [] pairStoreSeen_nil_card_le5 ...
```

Exact bound comparison: **both `b5ExactBound` and `b5D4Bound` are completely unchanged** under the allocation-abort restatement. When `ProverAllocAvailable` holds, `FwalletAllocAbort = Fwallet` and `rngCapAllocAbort avail = rngCapOf5 avail`; when `¬ ProverAllocAvailable`, `FwalletAllocAbort` returns `(none, (st.1 + 1, st.2))` and `rngCapAllocAbort avail = fun _ => 0`, so every honest call publishes nothing and preserves the nonce store, matching the pure model truncated at `0` with zero additional error term.

---

### 23.3 Premise Classification (B14-2 Adoption Citations Corrected; See Section 24.3 for Post-B14 `theoremB6_*` Table)

On `theoremA5`, every binder, arrow hypothesis, and structure field falls into categories **(i)**–**(iv)** (`0` unadopted `(v)` items). On `theoremB6_unified` and `theoremB6_inMemory`, the hidden global branch `ProverAllocAvailable` inside `FwalletAllocAbort` / `rngCapAllocAbort` remains in category **(v)** (`AUDIT-B14.md` finding B14-1; see Section 24).

#### 23.3.1 Shared Pool / F1 Premises (`theoremA5`, `theoremB6_unified`, `theoremB6_inMemory`)

| # | Premise / Binder | Class | Verified Adoption Date / Delegation / Justification (B14-2 corrected) |
|---|---|---|---|
| A1 | `{S : Type}`, `dc`, `lc`, `D`, `d`, `cellBytes1`, `refBytes`, `select`, `step`, `nPre`, `nCamp`, `state`, `padding`, `Q`, `k`, `pool`, `token`, `system`, `master`, `masterBytes`, `cellLamports`, `deployState`, `runner`, `rootEnv`, `natives`, `Q_P_ext`, `g` | **(iii)** | Experiment parameters, carriers, keys, and quantities chosen by the reader. |
| A2 | `ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8` | **(i) [class-level]** | Covered by the 9–10 Nov 2026 trust-boundary class (`core::slice::ChunksExact` + `Iterator::any` on `AspisX1`); no separate per-text owner-decision record for the `AspisX1` constant (7 Dec `PAIteratorAnyChunksExactU8` adopted the `ProverAspis` constant). |
| A3 | `borrow : S2TrustedSdkBorrow.tryBorrowData ...`, `deref : S2TrustedSdkBorrow.refDeref refBytes` | **(i) [class-level]** | Covered by the 4 Nov runtime class, 10 Nov trust-boundary class, and 12 Nov account-write boundary (`AccountInfo::try_borrow_data`, `Ref::deref`); no separate per-text owner-decision record. |
| A4 | `rows : DoubleSpendRowsE2E ...` (36 fields) | **(i)** + **(iii)** + **(iv)** | Per-text **(i)**: `ownerRow` (8 Dec 2026), `hLamportsCarried` (9 Dec 2026), `bytesRow` totality (19 Nov 2026). Class-level **(i)** (4 Nov runtime class, 10 Nov trust-boundary class, 12 Nov account-write boundary; no separate per-text record): 22 SDK/CPI/write-boundary fields (`systemId`, `tokenId`, `eqRow`, `clone`, `metas`, `builders` [8], `createBoundary`/`createFrame`/`unsignedFrame`/`signedFrame`/`verifierBoundary`/`verifierFrame`/`boundary`/`frame`, `createMeta`/`allocateMeta`/`assignMeta`/`transferMeta`, `writeBoundary`/`writeFrame`/`lamportBoundary`, `hBorrowCarried`). **(iv)**: `hPoolNeSys`, `hPoolNeTok`. **(iii)**: 9 abstract transition/predicate fields (`createExecute`, `unsigned`, `signed`, `VerifierAccepts`, `response`, `verifier`, `execute`, `writePost`, `lamportPost`). |
| A5 | `ContractReserve : AllocatorABICompilerSourceToELF.tryReserveExact` | **(i) [class-level]** | Covered by the 10 Nov 2026 trust-boundary class (preservation-only on `Ok`, no success claim, on `AspisX1`); no separate per-text owner-decision record for the `AspisX1` constant (mirrors `ProverAspis` `StdVecTryReserveExactContents` adopted per-text on 7 Dec 2026). |
| A6 | `hBox8 : StdBoxArrayFromVec8Preserve AspisRefine.BorrowFix12.Lane12` *(replaces V1 `SourceStart.boxFromVec`)* | **(i) [per-text]** | **Adopted per-text 19 Dec 2026** (`E2EAdoptedRows20261219.lean:93-96`; Rust `alloc/src/vec/mod.rs`, `alloc/src/boxed/convert.rs`; value preservation only, no success claim). |
| A7 | `1 ≤ nCamp`, `1 ≤ k`, SHA budget `≤ Q`, verifier calls `≤ k` | **(iii)** / **(iv)** | Campaign length and query budget parameters (`theoremB6_*` derives SHA and verifier budgets from `hC` via `driver4_sha_budget_le_of_toOwnDriver6`). |
| A8 | `AdoptedTxRows` | **(i)** + **(iv)** | Class-level **(i)**: `preprocess13` (4 Nov runtime class). Per-text **(i)**: `FailedTransactionRow43` (**18 Nov 2026**), `EntryOwner8`/`EntryData`/`EntryLamports` (**18 Nov 2026**), `AllCallsSucceeded` (**18 Nov 2026**), `AtomPoolOwnerWrite` (**8 Dec 2026**), `ClusterRentMinAt` and `NestedPoolGateS` (**9 Dec 2026**), `WriteOwnAccountBoundsRow`, `ZRowS`, `ZeroAssignAtomRow` (**11 Dec 2026**), `RuntimeFaithfulPool33S` (**8, 9, 10, 11, 13 Dec 2026**). Structural **(iv)**: `TreeEndpoints` (`Execution21` tree well-formedness, not a runtime row). |
| A9 | `PreprocessFeePayerOwnerRow`, `AgaveExecutesPoolEntrypointRow`, `OnReplies log (CpiReturnDataAttributionRow dc lc)`, `SignedCopyCpiReadbackRow32` | **(i) [per-text]** | **Adopted per-text 14 Dec 2026** (four Agave runtime rows; the last two form the trusted toolchain boundary). |
| A10 | `SignedCopyOwnerAndAccountReadbackRow32` on committed Pool `AS8I` root calls *(replaces V2 `SourceStart.hInitBody`)* | **(i) [per-text]** | **Adopted per-text 19 Dec 2026** (`E2EAdoptedRows20261219.lean:225-231`; Agave `invoke_context.rs` + `account_write.rs:168-191`; mirrors 14 Dec `SignedCopyCpiReadbackRow32`). |
| A11 | Tracked master deployment history: `∃ pre initTx rest, fullTs = pre ++ initTx :: rest ∧ Nonempty (SourceStartClean pool master masterBytes initTx)` *(pure deployment-history fields only: `hMasterBytes`, `hClean : PreInitClean`, committed `AS8I` root targeting `pool` and `master`)* | **(iv)** | Pure satisfiable deployment-history premise (`E2EAdoptedRows20261219.lean:541-563`); zero `boxFromVec`, zero `hInitBody`. |
| A12 | `∀ nv ∈ natives, 0 < nv.rentMin` and pre-campaign `NativeVaultShape ∧ rentMin ≤ copied_lamports` | **(iv)** | Satisfiable Solana native-vault rent-exemption setup. |
| A13 | `Bounded.CollisionBound ... NotePreimage.commit 3 Q_P_ext (f1CollisionAllowance nPre nCamp) f1Strat` | **(ii)** | **Adopted 9–10 Dec 2026** (bounded Poseidon2 collision resistance). |

#### 23.3.2 Additional F2 / Multi-User / Prover Premises (`theoremB6_unified` and `theoremB6_inMemory`)

| # | Premise / Binder | Class | Verified Adoption Date / Justification (B14-2 corrected) |
|---|---|---|---|
| B1 | `{Base I S_pre S_st UA W ViewAux Aux}`, `NU`, `pad`, `Phi_real`, `baseLaw`, `mkI`, `sched`, `ownerOf`, `key`, `extra`, `nNotes`, `view`, `saltsOf`, `planOf`, `aux`, `preSelect`, `preStep`, `sPre0`, `stStore`, `seen`, `availState`, `ioOk`, `ioNext`, `s0`, `wrap32`, `wrap64`, `avail`, `failure`, `dupAbort`, `initHist`, `simInitHist`, `cost`, `charges`, `exposed`, `x0`, `interp`, `rest`, `ownDrv`, `uadv`, `b`, `dom`, `outside`, `base`, `program`, `t`, `Q_hkdf`, `QA`, `Q_P_adv`, `Q_P_hon`, budget range inequalities (`1 ≤ NU`, `b.submissions = nPre + nCamp`, `b.work + 1526 * b.calls ≤ 2^100`, `b.submissions ≤ 2^100`, `b.calls ≤ 2^20`, `1 ≤ b.calls`) | **(iii)** | Parameters, carriers, drivers, and budgets chosen by the reader (`stStore`/`s0` discharged in `theoremB6_inMemory` by `inMemoryPairKeyStore` / `[]`). |
| B2 | `hnonempty`, `wc : WalletStoreContractLive` (discharged in `theoremB6_inMemory`), `hseen0` (discharged in `theoremB6_inMemory`), `hok : InterpOK interp` | **(iv)** | Satisfiable experiment / store / interpolator preconditions. |
| B3 | `contents_exact`, `hco`, `htz`, `hrange`, `sortTotal`, `sortAdopted`, `dedupTotal`, `dedupAdopted`, `zRow`, `row32`, `row64`, `hasref32` *(plus `intoIter`, `htry_arr`, `hrev`, `guard2`, `hRevSpec` on `e2e-premises`, replaced by `revBits` in Section 24)* | **(i) [per-text]** | Verified per-text dates: `contents_exact` (`StdVecTryReserveExactContents`, **7 Dec 2026**, `OWNER-APPROVAL-LIST.md` A7-2); `hco`, `htz`, `sortAdopted`, `dedupAdopted`, `dedupTotal` (**16 Nov 2026**); `hrange` (`CoreIteratorAny.rangeUsizeProver`, **1 Dec 2026**); `sortTotal`, `zRow`, `row32`, `row64`, `hasref32`, `intoIter`, `htry_arr` (**7 Dec 2026**; `intoIter` and `htry_arr` also proved unconditionally from `Aeneas.Std` in Section 24); `StdU32ReverseBits` (**16 Nov & 19 Nov 2026**, deriving `guard2`, `hrev`, `hRevSpec`). |
| B4 | `hNotesCap`, `fullDrvFn` + `hFullDrvEq`, `hDomV`, `hA_avail`, `hdistinct`, `hreturned` (witness discharge uses `StdRows3`, adopted **2 Dec 2026**), `hwt`, `het`, `hmu`, `hnu`, `hguards`, `hdom`, `hWithin`, `hKey`, `hRowKey`, `hViewIndep`, `hPlanOf`, `hSaltsOf` | **(iv)** | Satisfiable multi-user experiment, schedule, domain, and view-independence conditions. |
| B5 | `hC : ∀ i, inSupp i → OwnInClass (own ...) b ((fullDrvFn ...).project realKDF)` where `fullDrv i := toOwnDriver6 dc lc padding (fullAdv i)` *(V7 discharged)* | **(iv)** | Pure adversary query-budget condition; `cappedCanonicalProgram_progReadsBounded` proves `ProgReadsBounded 1587` unconditionally for every `ShaCall`, leaving no `(v)` obligation inside `hC`. |
| B6 | `HKDFKeyIndependence` (**13 Dec 2026**), `KDFRandomOracle` (**10 Dec 2026**), `Bounded.CollisionBound ... nullifierPair` (**9–10 Dec 2026**) | **(ii)** | Owner-adopted cryptographic assumptions. |
| B7 | `FwalletAllocAbort` & `rngCapAllocAbort` (hidden global `if ProverAllocAvailable then Fwallet else stub`) | **(v) [HIDDEN / OBSTRUCTED]** | **Audit B14 finding B14-1 (CONFIRMED)**: V3–V6 (`reserve72`, `hAlloc57`, `halloc`, `havail8`) remain hidden inside `ProverAllocAvailable`; per-call replacement on the frozen `1b85fbcc301` pin is formally obstructed (Section 24.1). |
| **Unadopted `(v)` count** | **`theoremA5`: 0; `theoremB6_*`: 1 hidden (`ProverAllocAvailable` = V3–V6)** | **`0` on A5; `1` on B6** | V1–V2 adopted 19 Dec 2026; V7 proved constructively; V3–V6 obstructed for per-call restatement on frozen `1b85fbcc301` (Section 24). |

---

### 23.4 Updated Conditional Non-Vacuity Witnesses

Both conditional non-vacuity theorems were updated and recompiled against the clean `theoremA5` and `theoremB6_inMemory`:

- `nonvacuity_theoremA5_conditional` (`proofs/end-to-end/E2ETheoremA5ConditionalNonVacuity.lean:1118-1370`): removes `BoxArrayFromVec8 Lane12` and `hInitBody`; uses `devnetExecRunner_sourceStartClean_cond`, adopted V1 (`hBox8`), and adopted V2 (`SignedCopyOwnerAndAccountReadbackRow32`). Zero unadopted premises.
- `nonvacuity_theoremB6_conditional` (`proofs/end-to-end/E2ETheoremB6ConditionalNonVacuity.lean:1974-2505`): removes all nine previously carried non-adopted binders — `reserve72`, `hAlloc57`, `halloc`, `havail8` (V3–V6), `hWdrDepth`, `hDblDepth`, `hForgedDepth` (V7, discharged via `witnessUadvCondOf_ownCampBounded6` using `cappedCanonicalProgram_progReadsBounded`), `BoxArrayFromVec8 Lane12` (V1), and `hInitBody` (V2). Carries only `ValidWithdrawalExecutes`, owner-adopted runtime/prover/std/crypto rows (including 2 Dec `StdRows3` and 19 Dec V1/V2), and `Phi_real := Phi_ideal` (explicitly disclosed example modelling choice). `nonvacuity_theoremB5_conditional` (targeting untouched `theoremB5_inMemory`) remains compiled and green in the same file.

---

### 23.5 Single-File Capped Compile Receipts and `#print axioms` Audit (19 December 2026)

Every module below compiled singly with `lake env lean -j3 -M7000` inside a dedicated Linux x86_64 cgroup scope (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `swaps=0`) against the pinned objects of base revision `a91c09e3b55` on the frozen HVZK release pin `1b85fbcc301`.

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | SHA-256 (prefix 16) | `#print axioms` summary |
|---|---:|---:|---:|---:|---|---|
| `E2EAdoptedRows20261219` | 0 | 3.37 | 5,346,768 | 0 | `2451bc474f9f3a24` | `stdBoxArrayFromVec8Preserve_sat` (3), `stdBoxArrayFromVec8Preserve_refutable` (3), `signedCopyOwnerAndAccountReadbackRow32_sat`, `signedCopyOwnerAndAccountReadbackRow32_refutable`, `producerReadbackFor_indexedInitCopyRecord_of_readbackRow32`, `source_sequence_of_adopted_20261219`, `pathLedger_of_deployed_history_clean`: 0 forbidden |
| `E2ETheoremA5` | 0 | 2.83 | 5,298,300 | 0 | `401c162521ea8965` | `AspisE2E.TheoremA.theoremA5`: **89 axioms** (`propext`, `choice`, `Quot.sound`, 86 frozen Aeneas externals); 0 forbidden |
| `E2ETheoremB6AbortCapped` | 0 | 11.19 | 6,665,696 | 0 | `2b4528e79ed4ac6d` | `cappedCanonicalProgram_progReadsBounded` (59), `cappedCanonicalProgram_eval_eq` (59), `driver4_sha_budget_le_of_toOwnDriver6` (68), `honestWalletStepContract_of_allocAbort` (28), `honest_note_theft_b6_bounded` (44), `e2e_pool_honest_note_theft6_imp_contract` (75): 0 forbidden |
| `E2ETheoremB6` | 0 | 6.91 | 6,479,716 | 0 | `36e0cb90e87ef978` | `AspisE2E.TheoremB6.theoremB6_unified`: **114 axioms**; `AspisE2E.TheoremB6.theoremB6_inMemory`: **114 axioms**; 0 forbidden |
| `E2ETheoremA5ConditionalNonVacuity` | 0 | 13.52 | 6,578,616 | 0 | `185c13c582ceda1e` | `nonvacuity_theoremA4_conditional` (89), `nonvacuity_theoremA5_conditional` (89), `theoremA5` (89): 0 forbidden |
| `E2ETheoremB6ConditionalNonVacuity` | 0 | 16.79 | 6,685,468 | 0 | `3e77e2d69b64bd81` | `uploadSeedLaw_H0_pos` (3), `unifiedSeedMass_H0_pos` (3), `stdRows3_opaque_externals_obstruction` (3), `nonvacuity_theoremB5_conditional` (114), `nonvacuity_theoremB6_conditional` (114), `theoremB6_inMemory` (114), `theoremB6_unified` (114): 0 forbidden |

Forbidden-axiom check across all three headline theorems (`theoremA5`, `theoremB6_unified`, `theoremB6_inMemory`):
- `sorryAx`: **0**
- `Lean.ofReduceBool`: **0**
- `Lean.trustCompiler`: **0**
- `ValidWithdrawal*`: **0**
- `Completeness*`: **0**
- `SameHashBytes`: **0**
- `ClaimsBoxOK`: **0**


---

## 24. Job `gm-e2eb6abort` (19 December 2026): Formal Obstruction to Per-Call Allocation-Abort Restatement of `theoremB6_*`, Removal of Five Redundant Prover Binders, and B14-2 Adoption-Citation Fixes (Branch `e2e-b6abort`)

Status: **PROVED OBSTRUCTION ON ITEMS 1–2 (STOPPED PER PROGRESS RULE); ITEMS 3–4 COMPLETED AND COMPILED**. Branch `e2e-b6abort` (from `e2e-sound` `a5e4b0f3e7e`) targets the frozen HVZK release pin `1b85fbcc301`. All four changed or added Lean modules compiled singly on the dedicated Linux x86_64 build host (`-j3`, `-M7000`, inside a cgroup scope with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `swaps=0`) with exit code `0` and zero forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `ValidWithdrawal*`, `Completeness*`, `SameHashBytes`, `ClaimsBoxOK`).

---

### 24.1 Formal Obstruction to Per-Call Allocation-Abort Restatement of `theoremB6_*` (Items 1–2, `E2ETheoremB6AllocObstruction.lean`)

Per the Progress Rule (`AGENTS.md` and common soundness rules), when a requested headline restatement cannot be proved without bundling premises or disconnecting the theorem from the translated Rust wallet `Fwallet`, we prove the exact obstruction once, record it in the ledger, and stop on that item. Ten machine-checked theorems in `proofs/end-to-end/E2ETheoremB6AllocObstruction.lean` establish four distinct obstructions on the frozen `1b85fbcc301` pin (together with exact positive results for `seen` monotonicity and stateless-availability stores such as `inMemoryPairKeyStore`).

#### 24.1.1 Real Rust Call-Site Order (`prover.rs:314–356`, `retry_attempt` `:970`)

Inside each attempt `k` of `prove_masked_with_attempt` (`crates/aspis-r1-cost-probe/src/prover.rs`):
1. **Line 314** (`reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest`): calls `nonce_store.reserve(...)` (mutating `&mut nonce_store` and advancing any stateful `availState` via `ioNext`) and runs the line-314 `MaskSampleExhausted` / zero-tape check.
2. **Line 319** (`pool_v1_pair_forest_copy_active_row_masks_v1` → `build_forest_schedule`, V3 `reserve72`): calls `Vec::try_reserve_exact` on `Vec U16` with capacity `72`.
3. **Line 344** (`derive_private_salts`, V5) and **Line 347** (`EncodingDomain::new`, V5): call `Vec::try_reserve_exact`.
4. **Line 348** (`build_with_material`, V4 `Stage57AllocationRequirements`) and **Line 356** (`prove_from_semantics`, V6 `Stage8AllocationRequirements`): call `Vec::try_reserve_exact` across stages 4–8.
5. **Lines 489–494** (`guard4` / `NonDegenerateCheck`): execute **after** lines 319–356.
6. **Line 970** (`retry_attempt`): retries only on `MaskSampleExhausted` or `NonDegenerateCheck`; any `Error::Semantic` or `Error::Allocation` from lines 319–356 aborts the payment immediately (`none` reply), keeping the mutated `nonce_store` from line 314.

#### 24.1.2 Four Machine-Checked Obstructions

| # | Obstruction | Machine-checked theorems (`E2ETheoremB6AllocObstruction.lean`) | Why `theoremB6_*` cannot be restated on frozen `1b85fbcc301` |
|---|---|---|---|
| **O1** | **Stateless global `try_reserve_exact` axiom** | `ProverAspis/FunsExternal.lean:177` (verified directly on frozen `ProverAspis/Funs.lean`) | `ProverAspis.alloc.vec.Vec.try_reserve_exact {T} (A) : Vec T → Usize → Result (Result Unit TryReserveError × Vec T)` is a single global pure function with no call index, attempt index, or allocator state parameter (unlike `AttemptSecretsProvider` and `StateOnlyMaskNonceStore`, which are generic Rust traits). Frozen `Fwallet` (`emittedWrapDCallStep`) calls this global axiom at 7 sites with constant arguments. Consequently, Lean cannot model distinct per-call or adversarial outcomes for `Fwallet` directly; any per-call wrapper `FwalletPerCall allocSched` delegating to `Fwallet` on `allocSched = true` equals `Fwallet` on the all-succeed schedule, where `try_reserve_exact` cannot be discharged from adopted `StdVecTryReserveExactContents` alone. |
| **O2** | **Direct OOM mutation + non-totality under adopted `StdVecTryReserveExactContents` + unused-size gap** | `build_forest_schedule_oom72`, `pool_v1_copy_active_row_masks_oom72`, `prove_masked_with_attempt_oom72_mutates_store_and_aborts`, `retry_attempt_semantic_aborts_keeping_mutated_store`, `prove_masked_with_attempt_panic72_fails`, `panicTre_satisfies_contents_and_refutes_reserve72` (plus `AuditB14Indep` Probe C1 `partialTre`) | On frozen `ProverAspis`, OOM at line 319 (`reserve72`) mutates `nonce_store → nonce_store1` (from line 314) and returns `ok (.Err Semantic, nonce_store1, ...)`, which `retry_attempt` aborts while keeping `nonce_store1`. Under adopted `StdVecTryReserveExactContents`, `try_reserve_exact` is not even total: `panicTre := fun _ _ _ => .fail .panic` vacuously satisfies `StdVecTryReserveExactContents`, refutes `reserve72`, and causes `extractOk` to leave `store` unmutated. Conversely, `partialTre` (failing only on unused `WideExact` at `n = 1#usize`) lets real `Fwallet` publish proofs while falsifying frozen `Stage8AllocationRequirements` (required by frozen `Fix32LivePerCall.oneCall_live_step_general`). |
| **O3** | **F1↔F2 desynchronization breaks theft transfer without a synchronized allocation outcome** | `f1_f2_desync_under_oom_breaks_theft_transfer` | Dropping V3–V6 and removing the global branch from `UnifiedAdversary4.select4` makes `theoremB6_*` **false** under `oomTre`. In `select4`, the F1 campaign executes the pure SHA-metered `honestWalletModelProg` (publishing a valid honest proof), which the adversary replays to Pool (`calls`), while F2 (`Fwallet` under `oomTre`) aborts returning `none` (`f2Log = []`). `f1_f2_desync_under_oom_breaks_theft_transfer` proves directly on `E2EPoolHonestNoteTheft5` and `HonestNoteTheftContractFor` that `E2EPoolHonestNoteTheft5` evaluates to `True` while `HonestNoteTheftContractFor` evaluates to `False`, breaking F1↔F2 theft transfer and the `2^-100` bound. Moreover, `select4` cannot invoke `Fwallet` directly because `select4` must be a SHA-query-metered `MemoizedProgramLaw.Program`, and converting `Fwallet` to that program requires `Fwallet_fresh_nz_step` (which requires V3–V6). |
| **O4** | **Stateful `availState` non-identifiability on `theoremB6_unified` under mid-attempt OOM** | `stateful_store_availState_nonidentifiable_of_mid_attempt_oom` | Even if `ProverAspis` were re-extracted with a parameterized allocator trait, `prover.rs:314` (`nonce_store.reserve` + `MaskSampleExhausted`) precedes line 319 (`reserve72`), which precedes lines 489–494 (`guard4` / `NonDegenerateCheck`). For a general stateful `WalletStoreContractLive` (`ioNext ≠ id`), an OOM at line 319 advances `availState` by `1 + (# consecutive MaskSampleExhausted attempts)` before aborting. `stateful_store_availState_nonidentifiable_of_mid_attempt_oom` constructs a finite-quota store (`UA = Nat`, `ioOk u := decide (u < 2)`, `ioNext u := u + 1`) and two executions with identical `(rC = 8, sC = 2, allocOk, repM = some (w, 1))` whose post-call `availState` values differ (`2` when attempt 0 fails at `MaskSampleExhausted` before line 319 vs `1` when attempt 0 fails at `guard4` after line 319). Because `nextAvailState` in `pageOutMaskWrap2` / `HonestWalletStepContract` sees only `(rC, sC, repM)`, it cannot identify the post-call `availState` for general stateful stores. |

#### 24.1.3 Exact Positive Results on the `prover.rs:314` Nonce Mutation (`E2ETheoremB6AllocObstruction.lean`)

On a faithful per-call / per-attempt / per-site model (`AllocSite := pairTree72 | saltsC1C2 | domainNew | stage57 | stage8`, mutating `nonce_store` at line 314 **before** evaluating any site's allocation outcome):
- **Nonce-store `seen` monotonicity holds unconditionally for every adversarial outcome schedule**: `callStore21AllocAbort_seen_subset` proves `seen nextStore ⊆ seen st ∪ batchNonces pc` for every schedule `allocOk : Fin 8 → AllocSite → Bool`. The line-314 reservation only records nonces from `batchNonces pc`, so `freshNzFailBound` is unchanged and pre-allocation nonce mutations do not leak extra information or invalidate `KeysFresh`.
- **Stateless-availability stores (`∀ u, ioNext u = u`, including `inMemoryPairKeyStore` where `UA = Unit`) keep `b5ExactBound` and `b5D4Bound` unchanged for every adversarial schedule**: `honestCallStore21AllocAbort_stateless_avail_eq` proves that on any stateless-availability store, per-call/per-attempt/per-site allocation aborts reduce strictly to reply truncation at `min (min rC (allocCapOf allocOk)) sC` (where `allocCapOf allocOk` is the first attempt `k` with an allocation failure, or `8` if all succeed) with `availState nextStore = availState st`. On such stores, aborts only remove honest proofs from the adversary's view and leave both `b5ExactBound` and `b5D4Bound` unchanged.

#### 24.1.4 Concrete Owner Options to Resolve V3–V6

1. **Option A (No re-extraction, frozen `1b85fbcc301` pin)**: Adopt narrowed exact-size off-chain client-host RAM rows for V3–V6 (at the exact constant sizes called by `prover.rs`, removing the over-broad unused-size quantifiers in `Stage57AllocationRequirements` / `Stage8AllocationRequirements`) as explicit named premises of `theoremB6_unified` and `theoremB6_inMemory`, eliminating the hidden `ProverAllocAvailable` branch in `FwalletAllocAbort` / `rngCapAllocAbort`.
2. **Option B (Re-extraction + prover-refinement replay)**: Refactor `crates/aspis-r1-cost-probe` and `crates/aspis-prover` to parameterize prover allocations over a generic allocator trait (matching `AttemptSecretsProvider` and `StateOnlyMaskNonceStore`), re-extract `ProverAspis`, replay the prover-refinement cone (`Fix31LivePerCall`, `Fix32LivePerCall`, `FixStorePerCall`, `AspisRRPageOut3Call`) over arbitrary environment-chosen allocation schedules, and either restrict `theoremB6` to stateless-availability stores (`inMemoryPairKeyStore`, where `honestCallStore21AllocAbort_stateless_avail_eq` already shows `b5ExactBound`/`b5D4Bound` hold unchanged) or extend `ManySpend` and `pageOutMaskWrap2` to expose pre-line-319 vs post-line-319 attempt refusal counts for stateful stores.

---

### 24.2 Removal of Five Redundant Prover Binders (Item 3, Before / After)

Audit B14 (§1, finding B14-3) listed five redundant prover binders on `theoremB6_unified`, `theoremB6_inMemory`, `honestWalletStepContract_of_allocAbort`, `honest_note_theft_b6_bounded`, and `nonvacuity_theoremB6_conditional`:

| Removed binder | Disposition | Discharging theorem (`E2ETheoremB6AbortCapped.lean`) | `#print axioms` |
|---|---|---|---|
| `(intoIter : StdVecIntoIterU16)` | **Proved unconditionally from `Aeneas.Std`** | `stdVecIntoIterU16_of_aeneas` | `[propext, choice, Quot.sound]` (`3` axioms) |
| `(htry_arr : StdTryFromSliceArrayRow)` | **Proved unconditionally from `Aeneas.Std`** | `stdTryFromSliceArrayRow_of_aeneas` | `[propext, choice, Quot.sound]` (`3` axioms) |
| `(hrev : StdU32ReverseBitsRow)` | **Derived** from single adopted `revBits : PTOP.R2L.C.StdU32ReverseBits` | `hrev_of_revBits_b6` | `3` axioms (`propext`, `Quot.sound`, `core.num.U32.reverse_bits`) |
| `(hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)` | **Derived** from single adopted `revBits : PTOP.R2L.C.StdU32ReverseBits` | `hRevSpec_of_revBits_b6` | `4` axioms (`propext`, `choice`, `Quot.sound`, `core.num.U32.reverse_bits`) |
| `(guard2 : GuardLibraryRows2)` | **Derived** from proved `platformWord_holds`, already-bound `contents_exact`, `sortAdopted`, `dedupAdopted`, and single adopted `revBits` | `mkGuardLibraryRows2_b6` | `8` axioms (3 standard + 5 frozen Aeneas externals) |

**Exact Before / After Binder Diff on `theoremB6_unified`, `theoremB6_inMemory`, `honestWalletStepContract_of_allocAbort`, `honest_note_theft_b6_bounded`, and `nonvacuity_theoremB6_conditional`** (net `-4` binders):

- **Before (`a5e4b0f3e7e`)**:
```lean
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
```
- **After (`e2e-b6abort`, `proofs/end-to-end/E2ETheoremB6.lean:243-246`, `:800-803`)**:
```lean
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (zRow : ZeroizingArray32Row)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
```

All conclusions, bounds (`b5ExactBound`, `b5D4Bound`), and axiom closures (`114` axioms on both `theoremB6_unified` and `theoremB6_inMemory`) are unchanged.

---

### 24.3 Complete Premise Table for `theoremB6_unified` and `theoremB6_inMemory` (Post-B14, B14-2 Corrected)

Taxonomy: **(i)** owner-adopted runtime/SDK/Rust std row (`[per-text]` vs `[class-level]` delegation); **(ii)** owner-adopted cryptographic assumption; **(iii)** parameter/carrier/quantity chosen by the reader; **(iv)** natural experiment/campaign/structural/deployment condition; **(v)** unadopted fact or hidden refinement gap.

| # | Premise / Binder / Hidden Condition | Class | Verified Adoption Date / Delegation / Status |
|---|---|---|---|
| 1 | Type variables `{Base I S_pre S_st UA W ViewAux Aux}`, `NU`, `dc`, `lc`, `D`, `d0`, `pad`, `cellBytes1`, `refBytes`, `pool`, `token`, `system`, `master`, `masterBytes`, `cellLamports`, `deployState`, `natives`, `Phi_real`, `baseLaw`, `mkI`, `sched`, `ownerOf`, `key`, `extra`, `nNotes`, `view`, `saltsOf`, `planOf`, `aux`, `preSelect`, `preStep`, `sPre0`, `nPre`, `nCamp`, `padding`, `runner`, `rootEnv`, `stStore`, `seen`, `availState`, `ioOk`, `ioNext`, `s0`, `wrap32`, `wrap64`, `avail`, `failure`, `dupAbort`, `initHist`, `simInitHist`, `cost`, `charges`, `exposed`, `x0`, `interp`, `rest`, `ownDrv`, `uadv`, `b`, `dom`, `outside`, `base`, `program`, `t`, `Q_hkdf`, `QA`, `Q_P_adv`, `Q_P_hon`, budget range inequalities (`1 ≤ NU`, `1 ≤ nCamp`, `b.submissions = nPre + nCamp`, `b.work + 1526 * b.calls ≤ 2^100`, `b.submissions ≤ 2^100`, `b.calls ≤ 2^20`, `1 ≤ b.calls`) | **(iii)** | Parameters, carriers, drivers, and budgets chosen by the reader (`stStore`, `seen`, `availState`, `ioOk`, `ioNext`, `s0` instantiated in `theoremB6_inMemory` by `inMemoryPairKeyStore` / `[]`). |
| 2 | `ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8` | **(i) [class-level]** | 9–10 Nov 2026 trust-boundary class (`AspisX1` constant; no separate per-text owner-decision record). |
| 3 | `ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact` | **(i) [class-level]** | 10 Nov 2026 trust-boundary class (`AspisX1` preservation-only on `Ok`, no success claim; no separate per-text owner-decision record). |
| 4 | `borrow : S2TrustedSdkBorrow.tryBorrowData ...`, `deref : S2TrustedSdkBorrow.refDeref refBytes` | **(i) [class-level]** | 4 Nov runtime class, 10 Nov trust-boundary class, 12 Nov account-write boundary (no separate per-text record). |
| 5 | `rows : DoubleSpendRowsE2E ...` (36 fields) | **(i)** + **(iii)** + **(iv)** | Per-text **(i)**: `ownerRow` (**8 Dec 2026**), `hLamportsCarried` (**9 Dec 2026**), `bytesRow` totality (**19 Nov 2026**). Class-level **(i)** (4 Nov / 10 Nov / 12 Nov delegations; no separate per-text record): 22 SDK/CPI/write-boundary fields (`systemId`, `tokenId`, `eqRow`, `clone`, `metas`, `builders` [8], CPI boundaries/frames [8], meta flags [4], `writeBoundary`/`writeFrame`/`lamportBoundary`, `hBorrowCarried`). **(iv)**: `hPoolNeSys`, `hPoolNeTok`. **(iii)**: 9 abstract transition/predicate fields. |
| 6 | `hBox8 : StdBoxArrayFromVec8Preserve AspisRefine.BorrowFix12.Lane12` (V1) | **(i) [per-text]** | Adopted per-text **19 Dec 2026** (value preservation only, no success claim). |
| 7 | `AdoptedTxRows` | **(i)** + **(iv)** | Class-level **(i)**: `preprocess13` (4 Nov runtime class). Per-text **(i)**: `FailedTransactionRow43` (**18 Nov 2026**), `EntryOwner8`/`EntryData`/`EntryLamports` (**18 Nov 2026**), `AllCallsSucceeded` (**18 Nov 2026**), `AtomPoolOwnerWrite` (**8 Dec 2026**), `ClusterRentMinAt` & `NestedPoolGateS` (**9 Dec 2026**), `WriteOwnAccountBoundsRow` & `ZRowS` & `ZeroAssignAtomRow` (**11 Dec 2026**), `RuntimeFaithfulPool33S` (**8, 9, 10, 11, 13 Dec 2026**). Structural **(iv)**: `TreeEndpoints` (`Execution21` tree well-formedness). |
| 8 | `PreprocessFeePayerOwnerRow`, `AgaveExecutesPoolEntrypointRow`, `OnReplies log (CpiReturnDataAttributionRow dc lc)`, `SignedCopyCpiReadbackRow32` | **(i) [per-text]** | Adopted per-text **14 Dec 2026** (last two form the trusted toolchain boundary). |
| 9 | `SignedCopyOwnerAndAccountReadbackRow32` on committed Pool `AS8I` root calls (V2) | **(i) [per-text]** | Adopted per-text **19 Dec 2026** (replaces `SourceStart.hInitBody`). |
| 10 | `contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents` | **(i) [per-text]** | Adopted per-text **7 Dec 2026** (`OWNER-APPROVAL-LIST.md` A7-2; preserves `v'.val = v.val` on any non-panicking Aeneas return `Result.ok (r, v')`, covering both Rust `Ok(())` and `Err(TryReserveError)`, with no success claim). |
| 11 | `hco`, `htz`, `sortAdopted`, `dedupAdopted`, `dedupTotal` | **(i) [per-text]** | Adopted per-text **16 Nov 2026** (`OWNER-APPROVAL-LIST.md` A-3, A-4, A-10, A-11, A-15). |
| 12 | `hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver` | **(i) [per-text]** | Adopted per-text **1 Dec 2026** (`OWNER-APPROVAL-LIST.md` A-8). |
| 13 | `sortTotal`, `zRow`, `row32`, `row64`, `hasref32` | **(i) [per-text]** | Adopted per-text **7 Dec 2026** (`OWNER-APPROVAL-LIST.md` §3 Class A7). |
| 14 | `revBits : PTOP.R2L.C.StdU32ReverseBits` *(replaces removed `guard2`, `hrev`, `hRevSpec`; `intoIter` and `htry_arr` proved unconditionally from `Aeneas.Std`)* | **(i) [per-text]** | Adopted per-text **16 Nov & 19 Nov 2026**. |
| 15 | `SourceStartClean pool master masterBytes initTx`, `∀ nv ∈ natives, 0 < nv.rentMin`, pre-campaign `NativeVaultShape ∧ rentMin ≤ copied_lamports` | **(iv)** | Pure deployment-history and Solana native-vault rent-exemption setup. |
| 16 | `hnonempty`, `wc : WalletStoreContractLive`, `hseen0`, `hok : InterpOK interp`, `hNotesCap`, `fullDrvFn` + `hFullDrvEq`, `hDomV`, `hA_avail`, `hdistinct`, `hreturned` (witness discharge uses `StdRows3`, adopted **2 Dec 2026**), `hwt`, `het`, `hmu`, `hnu`, `hguards`, `hC : OwnInClass` on `toOwnDriver6` (V7 discharged), `hdom`, `hWithin`, `hKey`, `hRowKey`, `hViewIndep`, `hPlanOf`, `hSaltsOf` | **(iv)** | Satisfiable experiment, schedule, domain, budget, and view-independence preconditions (`wc` and `hseen0` proved in `theoremB6_inMemory`). |
| 17 | `Bounded.CollisionBound ... NotePreimage.commit` (F1), `Bounded.CollisionBound ... nullifierPair` (F2), `KDFRandomOracle`, `HKDFKeyIndependence` | **(ii)** | Owner-adopted cryptographic assumptions: Poseidon2 CR (**9–10 Dec 2026**), SHA-256 KDF ROM (**10 Dec 2026**), HKDF-SHA256 PRF key independence (**13 Dec 2026**). |
| 18 | **Hidden global branch `ProverAllocAvailable` inside `FwalletAllocAbort` and `rngCapAllocAbort`** (conjunction of V3 `reserve72`, V4 `hAlloc57`, V5 `halloc`, V6 `havail8`) | **(v) [UNADOPTED / OBSTRUCTED]** | **Open / obstructed on frozen `1b85fbcc301`** (`AUDIT-B14.md` finding B14-1; four formal obstructions proved in `E2ETheoremB6AllocObstruction.lean`, §24.1). Requires owner decision between Option A (adopt exact-size host-RAM rows) and Option B (re-extract `ProverAspis` with parameterized allocator trait + prover-refinement replay). |

---

### 24.4 Single-File Capped Compile Receipts and `#print axioms` Audit (`e2e-b6abort`, 19 December 2026)

Every changed or added module below compiled singly with `lake env lean -j3 -M7000` inside a dedicated Linux x86_64 cgroup scope (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `swaps=0`) against the pinned objects of `a5e4b0f3e7e` on the frozen HVZK release pin `1b85fbcc301`.

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | SHA-256 (prefix 16) | `#print axioms` summary |
|---|---:|---:|---:|---:|---|---|
| `E2ETheoremB6AbortCapped` | 0 | 11.49 | 6,678,540 | 0 | `4abb93b722d9b320` | `stdTryFromSliceArrayRow_of_aeneas` (3), `stdVecIntoIterU16_of_aeneas` (3), `hrev_of_revBits_b6` (3), `hRevSpec_of_revBits_b6` (4), `mkGuardLibraryRows2_b6` (8), `cappedCanonicalProgram_progReadsBounded` (59), `cappedCanonicalProgram_eval_eq` (59), `driver4_sha_budget_le_of_toOwnDriver6` (68), `honestWalletStepContract_of_allocAbort` (28), `honest_note_theft_b6_bounded` (44), `e2e_pool_honest_note_theft6_imp_contract` (75): 0 forbidden |
| `E2ETheoremB6` | 0 | 6.95 | 6,484,500 | 0 | `b31f33c3d852aecf` | `AspisE2E.TheoremB6.theoremB6_unified`: **114 axioms**; `AspisE2E.TheoremB6.theoremB6_inMemory`: **114 axioms** (`propext`, `choice`, `Quot.sound`, 111 frozen Aeneas externals); 0 forbidden |
| `E2ETheoremB6AllocObstruction` | 0 | 5.19 | 6,487,564 | 0 | `08f7a641d5968ed9` | `build_forest_schedule_oom72` (5), `pool_v1_copy_active_row_masks_oom72` (7), `prove_masked_with_attempt_oom72_mutates_store_and_aborts` (18), `retry_attempt_semantic_aborts_keeping_mutated_store` (18), `prove_masked_with_attempt_panic72_fails` (18), `panicTre_satisfies_contents_and_refutes_reserve72` (5), `f1_f2_desync_under_oom_breaks_theft_transfer` (15), `callStore21AllocAbort_seen_subset` (3), `honestCallStore21AllocAbort_stateless_avail_eq` (3), `stateful_store_availState_nonidentifiable_of_mid_attempt_oom` (2): 0 forbidden |
| `E2ETheoremB6ConditionalNonVacuity` | 0 | 17.12 | 6,692,100 | 0 | `8a7c19a629118733` | `uploadOracleLaw_H0_pos` (3), `uploadSeedLaw_H0_pos` (3), `unifiedSeedMass_H0_pos` (3), `stdRows3_opaque_externals_obstruction` (3), `witnessUadvCond_strict_query_lower_bounds` (59), `driver_sevenRoundCond_visible` (68), `nonvacuity_theoremB5_conditional` (114), `nonvacuity_theoremB6_conditional` (114), `theoremB6_inMemory` (114), `theoremB6_unified` (114): 0 forbidden |

Forbidden-axiom check across `theoremB6_unified`, `theoremB6_inMemory`, and all 4 modules above: `sorryAx` = `0`, `Lean.ofReduceBool` = `0`, `Lean.trustCompiler` = `0`, `ValidWithdrawal*` = `0`, `Completeness*` = `0`, `SameHashBytes` = `0`, `ClaimsBoxOK` = `0`.


---

## 25. Explicit Named Allocation Premise `HonestProverAllocSucceeds` on `theoremB6_*` (Branch `e2e-b6premise`, 19 December 2026)

Status: **COMPLETE AND COMPILED — ZERO UNADOPTED-HIDDEN PREMISES ON `theoremB6_unified` AND `theoremB6_inMemory`**. Following the proved per-call allocation-abort obstruction on the frozen `1b85fbcc301` pin (`E2ETheoremB6AllocObstruction.lean`, Section 24), the owner decided on 19 December 2026 to remove the hidden global branch (`FwalletAllocAbort` / `rngCapAllocAbort` / `ProverAllocAvailable`) from `theoremB6_unified` and `theoremB6_inMemory` and expose the honest-device client-prover allocation facts V3–V6 as one explicit named premise, `HonestProverAllocSucceeds`. `HonestProverAllocSucceeds` is **not** an adopted soundness row (the owner's 16 December 2026 rule that allocation-success rows are never adopted soundness rows stands); `theoremB6_unified` and `theoremB6_inMemory` cover honest client devices whose finite prover allocations succeed and invoke `Fwallet` and `rngCapOf5` directly.

Branch `e2e-b6premise` (from `e2e-sound` `ffeacf53b0b`) targets the frozen HVZK release pin `1b85fbcc301`. All four changed or dependent B6 modules compiled singly on the dedicated Linux x86_64 build host (`-j3`, `-M7000`, inside a cgroup scope with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `swaps=0`) with exit code `0`, zero errors, zero `ProverAllocAvailable` / `FwalletAllocAbort` / `rngCapAllocAbort` declarations in the headline dependency closure, and zero forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `ValidWithdrawal*`, `Completeness*`, `SameHashBytes`, `ClaimsBoxOK`).

---

### 25.1 Definition and Exact Finite Allocation Sizes of `HonestProverAllocSucceeds`

Source: `proofs/end-to-end/E2ETheoremB6AbortCapped.lean:880-884`.

```lean
/-- Explicit premise, not adopted (owner 19 Dec 2026); B6 covers honest devices whose small
allocations succeed. Per the 16 Dec 2026 owner rule, allocation-success rows are never adopted
soundness rows. -/
structure HonestProverAllocSucceeds : Prop where
  reserve72 : I2.StdVecTryReserveExactRows72Success
  stage57 : NativeAllocationSuccess Stage57AllocationRequirements
  stage4 : PTOP.R2L.FixClosure.Stage4AllocSuccess
  stage8 : NativeAllocationSuccess Stage8AllocationRequirements
```

Each of the four fields constrains `ProverAspis.alloc.vec.Vec.try_reserve_exact` on `alloc.alloc.Global` to finite client-prover buffer sizes required by the frozen `1b85fbcc301` prover (`Fwallet_fresh_nz_step`); none quantifies over unbounded `n`:

| Field | `AUDIT-B13` item | Exact Rust element types and element counts | Exact byte scale |
|---|---|---|---|
| `reserve72` | **V3** (`I2.StdVecTryReserveExactRows72Success`) | `Vec PoolV1PairCopyRowLinkV1` of length 64 reserving `72` elements (total `136` links) | `≈ 816 B` (`< 1 KiB`) |
| `stage57` | **V4** (`NativeAllocationSuccess Stage57AllocationRequirements`) | Empty `Vec` for `Usize` (`n ∈ {2, 27}`), `host_commitment.Word` (`n ∈ {2, 27}`), `Array WideExact 1024` (`n ∈ {2, 27}`), `Array U8 32` (`n = 262,144`), `Vec M31` (`n = 4`), `Vec QM31` (`n = 4`), `M31` (`n ≤ 1,048,576`), `QM31` (`n ≤ 1,048,576`) | `96 B` to `16 MiB` (`1,048,576 × 16 B` for `QM31`; `8 MiB` for `262,144 × 32 B` salts; `864 KiB` for `27 × 1024` `WideExact`) |
| `stage4` | **V5** (`PTOP.R2L.FixClosure.Stage4AllocSuccess`) | Empty `Vec` for `Array U8 32` (`n = 262,144`), `Point M31` (`n = 262,144`), `Vec M31` (`n = 9`), `M31` (`n = 2 ^ (18 - d)` for `d < 9`) | `216 B` to `8 MiB` (`2 MiB` for `Point M31`; `≤ 1 MiB` for `M31` domain levels) |
| `stage8` | **V6** (`NativeAllocationSuccess Stage8AllocationRequirements`) | Empty `Vec` for `WideExact` (`n ≤ 262,144`), `Array U8 32` (`n = 262,144`) | `≤ 8 MiB` (`262,144 × 32 B` for `WideExact` and salts) |

*Factual note on buffer sizes*: `reserve72` (V3) is under `1 KiB` (`≈ 816 B`), whereas the Stage 4, Stage 5–7, and Stage 8 STARK prover buffers reach `8 MiB` (`262,144 × 32 B`) and `16 MiB` (`1,048,576 × 16 B` `QM31`). All four fields remain finite client-device heap allocations bounded to the exact sizes used by `prover.rs` on the frozen `1b85fbcc301` pin, and none is unbounded.

---

### 25.2 Exact Before / After Statements (`ffeacf53b0b` → `e2e-b6premise`)

All other binders, conclusions, deterministic invariants, derived `Reached.PathLedger` conclusions, `b5ExactBound`, `b5D4Bound`, V1 (`hBox8`), V2 (`SignedCopyOwnerAndAccountReadbackRow32` + `SourceStartClean`), V7 (`toOwnDriver6` / `cappedCanonicalProgram`), and the five removed redundant prover binders (`intoIter`, `htry_arr`, `guard2`, `hrev`, `hRevSpec`, replaced by `revBits`) are unchanged.

#### 25.2.1 `AspisE2E.TheoremB6.theoremB6_unified` and `theoremB6_inMemory` (`proofs/end-to-end/E2ETheoremB6.lean`)

- **Before (`ffeacf53b0b`)**:
  - Binder list omitted V3–V6 and hid them behind `ProverAllocAvailable` inside `FwalletAllocAbort` / `rngCapAllocAbort`:
    ```lean
        (hasref32 : ZeroizingAsRef32Row wrap32)
        (avail : Nat → Fin 8 → Fin 16 → Bool)
        ...
        let rngCap := rngCapAllocAbort avail
        ...
        -- inside `theftContractWin` and `poolTheftWin`:
        (FwalletAllocAbort (sched i) fb stStore avail (failure i) dupAbort)
    ```
- **After (`e2e-b6premise`, `proofs/end-to-end/E2ETheoremB6.lean:256-295`, `:435-465`, `:813-848`)**:
  - Single explicit named premise `(hAlloc : HonestProverAllocSucceeds)` added to both `theoremB6_unified` and `theoremB6_inMemory`; `FwalletAllocAbort`, `rngCapAllocAbort`, and `ProverAllocAvailable` are deleted and replaced directly by `Fwallet` and `rngCapOf5`:
    ```lean
        (hasref32 : ZeroizingAsRef32Row wrap32)
        -- Explicit premise, not adopted (owner 19 Dec 2026); B6 covers honest devices whose small allocations succeed:
        (hAlloc : HonestProverAllocSucceeds)
        (avail : Nat → Fin 8 → Fin 16 → Bool)
        ...
        let rngCap := rngCapOf5 avail
        ...
        -- inside `theftContractWin` and `poolTheftWin`:
        (Fwallet (sched i) fb stStore avail (failure i) dupAbort)
    ```
  - `honestWalletStepContract_of_allocAbort` is deleted and replaced by `honestWalletStepContract_of_allocSucceeds` (`E2ETheoremB6AbortCapped.lean:1191-1231`), which takes `(hAlloc : HonestProverAllocSucceeds)` and proves `HonestWalletStepContract ... (rngCapOf5 avail) (Fwallet ...)` directly from `Fwallet_fresh_nz_step`.
  - `honest_note_theft_b6_bounded` (`E2ETheoremB6AbortCapped.lean:2220-2455`) takes `(hAlloc : HonestProverAllocSucceeds)` and bounds `Fwallet` / `rngCapOf5` directly.

#### 25.2.2 `AspisE2E.TheoremB6ConditionalNonVacuity.nonvacuity_theoremB6_conditional` (`proofs/end-to-end/E2ETheoremB6ConditionalNonVacuity.lean`)

- **Before (`ffeacf53b0b`)**: instantiated `theoremB6_inMemory` with `rngCap := rngCapAllocAbort avail` and `FwalletAllocAbort`, leaving undecided whether `Fwallet` or the inert `none` stub ran.
- **After (`e2e-b6premise`, `E2ETheoremB6ConditionalNonVacuity.lean:2010-2050`, `:2190-2195`, `:2420-2430`)**: takes `(hAlloc : HonestProverAllocSucceeds)` explicitly and instantiates `theoremB6_inMemory` directly on `rngCap := rngCapOf5 avail` and `Fwallet (sched i) fb inMemoryPairKeyStore avail (failure i) true`.

---

### 25.3 Joint Satisfiability and Refutability of `HonestProverAllocSucceeds`

1. **Non-trivial size-bounded allocator model joint with adopted `StdVecTryReserveExactContents`** (`proofs/end-to-end/E2ETheoremB6AbortCapped.lean:928-1046`):
   - `honestProverAllocSucceeds_iff_param` proves `HonestProverAllocSucceeds ↔ HonestProverAllocSucceedsParam (@alloc.vec.Vec.try_reserve_exact)` (`6` axioms).
   - `boundedTryReserveModel` succeeds preserving contents when `n.val ≤ 1,048,576` and fails with `.fail .panic` when `n.val > 1,048,576`.
   - `honestProverAllocSucceeds_joint_sat` (`5` axioms) proves that `boundedTryReserveModel` simultaneously satisfies `HonestProverAllocSucceedsParam` (all four V3–V6 fields) and `I2.StdVecTryReserveExactContents` (adopted 7 Dec 2026), succeeds on a concrete `262,144 × 32 B` salt allocation, and rejects an oversized `1,048,577#usize` `QM31` request.
   - `honestProverAllocSucceeds_refutable` (`5` axioms) proves that both a panicking allocator and an OOM allocator (`ok (.Err err, v)`) satisfy `I2.StdVecTryReserveExactContents` while refuting `HonestProverAllocSucceedsParam`, confirming the premise is non-trivial and independent of `contents_exact`.
2. **Joint instantiation with all other B6 premises** (`nonvacuity_theoremB6_conditional`, `E2ETheoremB6ConditionalNonVacuity.lean:1972-2492`):
   - Reuses the 7-round conditional non-vacuity witness (`ValidWithdrawalExecutes`, concrete deploy state, `H0` in seed-law support, `Phi_real := Phi_ideal` example modeling choice, realistic budgets, V1/V2 adopted rows, single `revBits` row, V7 constructively discharged) together with `(hAlloc : HonestProverAllocSucceeds)` to instantiate `theoremB6_inMemory` directly on `Fwallet` and `rngCapOf5`.

---

### 25.4 Complete Premise Table for `theoremB6_unified` and `theoremB6_inMemory` (`e2e-b6premise`)

Taxonomy:
- **(i)** Owner-adopted runtime / SDK / Rust std row (with verified adoption date; `[per-text]` vs `[class-level]`);
- **(ii)** Owner-adopted standard cryptographic assumption (with verified adoption date);
- **(iii)** Parameter, carrier, or quantity chosen by the reader;
- **(iv)** Natural experiment, campaign, structural, or deployment condition;
- **(v-explicit)** Explicit named premise, not adopted (owner 19 Dec 2026);
- **(v-hidden)** Unadopted-hidden condition (**must be 0**).

| # | Premise / Binder | Class | Verified Adoption Date / Status |
|---|---|---|---|
| 1 | Type variables `{Base I S_pre S_st UA W ViewAux Aux}`, `NU`, `dc`, `lc`, `D`, `d0`, `pad`, `cellBytes1`, `refBytes`, `pool`, `token`, `system`, `master`, `masterBytes`, `cellLamports`, `deployState`, `natives`, `Phi_real`, `baseLaw`, `mkI`, `sched`, `ownerOf`, `key`, `extra`, `nNotes`, `view`, `saltsOf`, `planOf`, `aux`, `preSelect`, `preStep`, `sPre0`, `nPre`, `nCamp`, `padding`, `runner`, `rootEnv`, `stStore`, `seen`, `availState`, `ioOk`, `ioNext`, `s0`, `wrap32`, `wrap64`, `avail`, `failure`, `dupAbort`, `initHist`, `simInitHist`, `cost`, `charges`, `exposed`, `x0`, `interp`, `rest`, `ownDrv`, `uadv`, `b`, `dom`, `outside`, `base`, `program`, `t`, `Q_hkdf`, `QA`, `Q_P_adv`, `Q_P_hon`, budget inequalities (`1 ≤ NU`, `1 ≤ nCamp`, `b.submissions = nPre + nCamp`, `b.work + 1526 * b.calls ≤ 2^100`, `b.submissions ≤ 2^100`, `b.calls ≤ 2^20`, `1 ≤ b.calls`) | **(iii)** | Parameters, carriers, drivers, and budgets chosen by the reader (`stStore`, `seen`, `availState`, `ioOk`, `ioNext`, `s0` instantiated in `theoremB6_inMemory` by `inMemoryPairKeyStore` / `[]`). |
| 2 | `ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8` | **(i) [class-level]** | 9–10 Nov 2026 trust-boundary class (`AspisX1` constant; no separate per-text owner-decision record). |
| 3 | `ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact` | **(i) [class-level]** | 10 Nov 2026 trust-boundary class (`AspisX1` preservation-only on `Ok`, no success claim; no separate per-text owner-decision record). |
| 4 | `borrow : S2TrustedSdkBorrow.tryBorrowData ...`, `deref : S2TrustedSdkBorrow.refDeref refBytes` | **(i) [class-level]** | 4 Nov runtime class, 10 Nov trust-boundary class, 12 Nov account-write boundary (no separate per-text record). |
| 5 | `rows : DoubleSpendRowsE2E ...` (36 fields) | **(i)** + **(iii)** + **(iv)** | Per-text **(i)**: `ownerRow` (**8 Dec 2026**), `hLamportsCarried` (**9 Dec 2026**), `bytesRow` totality (**19 Nov 2026**). Class-level **(i)** (4 Nov / 10 Nov / 12 Nov delegations; no separate per-text record): 22 SDK/CPI/write-boundary fields (`systemId`, `tokenId`, `eqRow`, `clone`, `metas`, `builders` [8], CPI boundaries/frames [8], meta flags [4], `writeBoundary`/`writeFrame`/`lamportBoundary`, `hBorrowCarried`). **(iv)**: `hPoolNeSys`, `hPoolNeTok`. **(iii)**: 9 abstract transition/predicate fields. |
| 6 | `hBox8 : StdBoxArrayFromVec8Preserve AspisRefine.BorrowFix12.Lane12` (V1) | **(i) [per-text]** | Adopted per-text **19 Dec 2026** (value preservation only, no success claim). |
| 7 | `AdoptedTxRows` | **(i)** + **(iv)** | Class-level **(i)**: `preprocess13` (4 Nov runtime class). Per-text **(i)**: `FailedTransactionRow43` (**18 Nov 2026**), `EntryOwner8`/`EntryData`/`EntryLamports` (**18 Nov 2026**), `AllCallsSucceeded` (**18 Nov 2026**), `AtomPoolOwnerWrite` (**8 Dec 2026**), `ClusterRentMinAt` & `NestedPoolGateS` (**9 Dec 2026**), `WriteOwnAccountBoundsRow` & `ZRowS` & `ZeroAssignAtomRow` (**11 Dec 2026**), `RuntimeFaithfulPool33S` (**8, 9, 10, 11, 13 Dec 2026**). Structural **(iv)**: `TreeEndpoints` (`Execution21` tree well-formedness). |
| 8 | `PreprocessFeePayerOwnerRow`, `AgaveExecutesPoolEntrypointRow`, `OnReplies log (CpiReturnDataAttributionRow dc lc)`, `SignedCopyCpiReadbackRow32` | **(i) [per-text]** | Adopted per-text **14 Dec 2026** (last two form the trusted toolchain boundary). |
| 9 | `SignedCopyOwnerAndAccountReadbackRow32` on committed Pool `AS8I` root calls (V2) | **(i) [per-text]** | Adopted per-text **19 Dec 2026** (replaces `SourceStart.hInitBody`). |
| 10 | `contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents` | **(i) [per-text]** | Adopted per-text **7 Dec 2026** (`OWNER-APPROVAL-LIST.md` A7-2; preserves `v'.val = v.val` on any non-panicking Aeneas return `Result.ok (r, v')`, covering both Rust `Ok(())` and `Err(TryReserveError)`, with no success claim). |
| 11 | `hco`, `htz`, `sortAdopted`, `dedupAdopted`, `dedupTotal` | **(i) [per-text]** | Adopted per-text **16 Nov 2026** (`OWNER-APPROVAL-LIST.md` A-3, A-4, A-10, A-11, A-15). |
| 12 | `hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver` | **(i) [per-text]** | Adopted per-text **1 Dec 2026** (`OWNER-APPROVAL-LIST.md` A-8). |
| 13 | `sortTotal`, `zRow`, `row32`, `row64`, `hasref32` | **(i) [per-text]** | Adopted per-text **7 Dec 2026** (`OWNER-APPROVAL-LIST.md` §3 Class A7). |
| 14 | `revBits : PTOP.R2L.C.StdU32ReverseBits` *(replaces removed `guard2`, `hrev`, `hRevSpec`; `intoIter` and `htry_arr` proved unconditionally from `Aeneas.Std`)* | **(i) [per-text]** | Adopted per-text **16 Nov & 19 Nov 2026**. |
| 15 | `SourceStartClean pool master masterBytes initTx`, `∀ nv ∈ natives, 0 < nv.rentMin`, pre-campaign `NativeVaultShape ∧ rentMin ≤ copied_lamports` | **(iv)** | Pure deployment-history and Solana native-vault rent-exemption setup. |
| 16 | `hnonempty`, `wc : WalletStoreContractLive`, `hseen0`, `hok : InterpOK interp`, `hNotesCap`, `fullDrvFn` + `hFullDrvEq`, `hDomV`, `hA_avail`, `hdistinct`, `hreturned` (witness discharge uses `StdRows3`, adopted **2 Dec 2026**), `hwt`, `het`, `hmu`, `hnu`, `hguards`, `hC : OwnInClass` on `toOwnDriver6` (V7 discharged), `hdom`, `hWithin`, `hKey`, `hRowKey`, `hViewIndep`, `hPlanOf`, `hSaltsOf` | **(iv)** | Satisfiable experiment, schedule, domain, budget, and view-independence preconditions (`wc` and `hseen0` proved in `theoremB6_inMemory`). |
| 17 | `Bounded.CollisionBound ... NotePreimage.commit` (F1), `Bounded.CollisionBound ... nullifierPair` (F2), `KDFRandomOracle`, `HKDFKeyIndependence` | **(ii)** | Owner-adopted cryptographic assumptions: Poseidon2 CR (**9–10 Dec 2026**), SHA-256 KDF ROM (**10 Dec 2026**), HKDF-SHA256 PRF key independence (**13 Dec 2026**). |
| 18 | **`hAlloc : HonestProverAllocSucceeds`** (bundles V3 `reserve72`, V4 `stage57`, V5 `stage4`, V6 `stage8`) | **(v-explicit)** | **Explicit premise, not adopted (owner 19 Dec 2026)**; B6 covers honest devices whose finite prover allocations succeed (`16 Dec` rule that allocation-success rows are never adopted soundness rows stands). Jointly satisfiable with `contents_exact` (`honestProverAllocSucceeds_joint_sat`) and all other B6 premises (`nonvacuity_theoremB6_conditional`), and refutable (`honestProverAllocSucceeds_refutable`). |
| **Summary** | **Unadopted-hidden `(v-hidden)` count on `theoremB6_unified` and `theoremB6_inMemory`** | **`0`** | **`FwalletAllocAbort`, `rngCapAllocAbort`, and `ProverAllocAvailable` deleted completely (`0` occurrences in headline dependency closure).** |

---

### 25.5 Single-File Capped Compile Receipts and `#print axioms` Audit (`e2e-b6premise`, 19 December 2026)

Every module below compiled singly with `lake env lean -j3 -M7000` inside a dedicated Linux x86_64 cgroup scope (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `swaps=0`) against the pinned objects of base revision `ffeacf53b0b` on the frozen HVZK release pin `1b85fbcc301`.

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | SHA-256 (prefix 16) | `#print axioms` summary |
|---|---:|---:|---:|---:|---|---|
| `E2ETheoremB6AbortCapped` | 0 | 37.28 | 5,443,620 | 0 | `f1d2f60b4cf7d558` | `stdTryFromSliceArrayRow_of_aeneas` (3), `stdVecIntoIterU16_of_aeneas` (3), `hrev_of_revBits_b6` (3), `hRevSpec_of_revBits_b6` (4), `mkGuardLibraryRows2_b6` (8), `cappedCanonicalProgram_progReadsBounded` (59), `cappedCanonicalProgram_eval_eq` (59), `driver4_sha_budget_le_of_toOwnDriver6` (68), `honestProverAllocSucceeds_iff_param` (6), `honestProverAllocSucceeds_joint_sat` (5), `honestProverAllocSucceeds_refutable` (5), `honestWalletStepContract_of_allocSucceeds` (28), `honest_note_theft_b6_bounded` (44), `e2e_pool_honest_note_theft6_imp_contract` (75): 0 forbidden |
| `E2ETheoremB6` | 0 | 10.68 | 6,239,704 | 0 | `b479ea0cd66f31df` | `AspisE2E.TheoremB6.theoremB6_unified`: **114 axioms**; `AspisE2E.TheoremB6.theoremB6_inMemory`: **114 axioms** (`propext`, `choice`, `Quot.sound`, 111 frozen Aeneas externals); 0 forbidden |
| `E2ETheoremB6AllocObstruction` | 0 | 6.29 | 6,456,036 | 0 | `08f7a641d5968ed9` | All 10 obstruction/model theorems unchanged (2–18 axioms each): 0 forbidden |
| `E2ETheoremB6ConditionalNonVacuity` | 0 | 18.71 | 6,670,596 | 0 | `3fe0320beb92af69` | `uploadOracleLaw_H0_pos` (3), `uploadSeedLaw_H0_pos` (3), `unifiedSeedMass_H0_pos` (3), `stdRows3_opaque_externals_obstruction` (3), `witnessUadvCond_strict_query_lower_bounds` (59), `driver_sevenRoundCond_visible` (68), `nonvacuity_theoremB5_conditional` (114), `nonvacuity_theoremB6_conditional` (114), `theoremB6_inMemory` (114), `theoremB6_unified` (114): 0 forbidden |

Forbidden-axiom check across `theoremB6_unified`, `theoremB6_inMemory`, and all four compiled modules above: `sorryAx` = `0`, `Lean.ofReduceBool` = `0`, `Lean.trustCompiler` = `0`, `ValidWithdrawal*` = `0`, `Completeness*` = `0`, `SameHashBytes` = `0`, `ClaimsBoxOK` = `0`. Compiled `.olean` scan confirms zero declarations of `ProverAllocAvailable`, `FwalletAllocAbort`, or `rngCapAllocAbort` in `E2ETheoremB6AbortCapped.olean`, `E2ETheoremB6.olean`, and `E2ETheoremB6ConditionalNonVacuity.olean`.


---

## 26. Exact-Size Narrowing of `HonestProverAllocSucceeds` and `AUDIT-B15` Wording Fixes (Branch `e2e-allocsizes`, 19 December 2026)

Status: **COMPLETE AND COMPILED — `HonestProverAllocSucceeds` NARROWED STRICTLY TO EXACT DISCRETE PROVER CALL-SITE SIZES (`AUDIT-B15` B15-1 AND B15-2 RESOLVED)**. Base revision: `7aab14e98e0` (`e2e-sound` HEAD), targeting the frozen HVZK release pin `1b85fbcc301`.

All ten new or updated Lean modules compiled singly on the dedicated Linux x86_64 build host (`lake env lean -j3 -M7000`, inside a cgroup scope with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `swaps=0`) with exit code `0`, zero errors, zero `sorryAx`, and zero forbidden axioms (`Lean.ofReduceBool`, `Lean.trustCompiler`, `ValidWithdrawal*`, `Completeness*`, `SameHashBytes`, `ClaimsBoxOK`). Zero frozen `.olean` modules were modified or replayed. Both `b5ExactBound` and `b5D4Bound` remain definitionally unchanged.

---

### 26.1 Exact Before / After Premise Text (`7aab14e98e0` → `e2e-allocsizes`)

`HonestProverAllocSucceeds` remains an **explicit named non-adopted premise** on `theoremB6_unified` and `theoremB6_inMemory` (the 16 December 2026 owner rule that allocation-success rows are never adopted soundness rows stands; the 19 December 2026 owner decision exposes it explicitly on B6). The narrowing removes the whole-interval over-approximations `n.val ≤ 1048576` in V4 (`Stage57AllocationRequirements`) and `n.val ≤ 262144` in V6 (`Stage8AllocationRequirements`) flagged by `AUDIT-B15.md` finding `B15-1`.

- **Before (`7aab14e98e0`, `proofs/end-to-end/E2ETheoremB6AbortCapped.lean:881-885`)**:
  ```lean
  structure HonestProverAllocSucceeds : Prop where
    reserve72 : I2.StdVecTryReserveExactRows72Success
    stage57 : NativeAllocationSuccess Stage57AllocationRequirements
    stage4 : PTOP.R2L.FixClosure.Stage4AllocSuccess
    stage8 : NativeAllocationSuccess Stage8AllocationRequirements
  ```
  where `Stage57AllocationRequirements` quantified over the whole interval `n.val ≤ 1048576` for `M31` and `QM31`, and `Stage8AllocationRequirements` quantified over the whole interval `n.val ≤ 262144` for `WideExact`.

- **After (`e2e-allocsizes`, `proofs/end-to-end/E2ETheoremB6AbortCapped.lean:913-917`, using `proofs/end-to-end/E2EExactAllocStage8.lean:104-174`)**:
  ```lean
  def EvalExactSize (n : Usize) : Prop :=
    (∃ k : Nat, k < 8 ∧ n.val = 2 ^ k) ∨
    (∃ d : Nat, d < 9 ∧ n.val = 2 ^ (18 - d))

  def EncodeExactSize (n : Usize) : Prop :=
    EvalExactSize n ∨ n = 1048576#usize

  structure HonestProverAllocSucceeds : Prop where
    reserve72 : I2.StdVecTryReserveExactRows72Success
    stage57 : NativeAllocationSuccess AspisE2E.ExactAlloc.Stage57ExactAllocRequirements
    stage4 : PTOP.R2L.FixClosure.Stage4AllocSuccess
    stage8 : NativeAllocationSuccess AspisE2E.ExactAlloc.Stage8ExactAllocRequirements
  ```
  `Stage57ExactAllocRequirements` replaces `n.val ≤ 1048576` with `EncodeExactSize n` (18 discrete powers of two) for `M31` and `QM31`, keeping all six fixed-size branches (`Usize`, `host_commitment.Word`, `Array WideExact 1024` at `n ∈ {2, 27}`; `Array U8 32` at `n = 262144`; `Vec M31` and `Vec QM31` at `n = 4`) exact. `Stage8ExactAllocRequirements` replaces `n.val ≤ 262144` with `EvalExactSize n` (17 discrete powers of two) for `WideExact`, keeping `Array U8 32` at `n = 262144` exact. `reserve72` (V3) and `stage4` (V5) already quantified solely over exact call-site sizes and are retained unchanged.

- **Exact-size prover-refinement chain re-proved without touching frozen `.olean` files**:
  1. `proofs/end-to-end/E2EExactAllocStage8.lean`: defines `EvalExactSize`, `EncodeExactSize`, `Stage57ExactAllocRequirements`, `Stage8ExactAllocRequirements`; re-proves `stage8_exits_settled_exact` and `prove_from_semantics_eq_closedOpening6_sameRun_exact` under `Stage8ExactAllocRequirements`.
  2. `proofs/end-to-end/E2EExactAllocStage57Core.lean` & `proofs/end-to-end/E2EExactAllocStage57.lean`: re-proves `encoding_domain_evaluate_ind_gen_exact`, `encoding_domain_encode_total_gen_exact`, `encode_lanes_total_exact`, `stage5_exec_forward_exact`, `stage6_c2_commit_step_exact`, `stages5to7_to_stage8_values_clean_exact`, `stage5_entry_relation_of_payment_exact`, and `s57EncodeC2_eq_encodeC223_exact` under `Stage57ExactAllocRequirements`.
  3. `proofs/end-to-end/E2EExactAllocJoinMid.lean`, `proofs/end-to-end/E2EExactAllocJoin.lean`, and `proofs/end-to-end/E2EExactAllocWallet.lean`: re-proves `JoinRowsExact`, `emittedRetryReplyAndStore_eq_model_quick_allSlots_exact`, `emittedRetryReplyAndStoreGen_eq_modelStore_exact`, `Femitted_eq_FmodelAllSlots_exact`, `oneCall_live_step_general_exact`, and `Fwallet_fresh_nz_step_exact` under `Stage57ExactAllocRequirements` and `Stage8ExactAllocRequirements`.
  4. `proofs/end-to-end/E2ETheoremB6AbortCapped.lean`: switches `honestWalletStepContract_of_allocSucceeds` to `Fwallet_fresh_nz_step_exact` and updates `HonestProverAllocSucceeds`, `HonestProverAllocSucceedsParam`, `honestProverAllocSucceeds_iff_param`, and `honestProverAllocSucceeds_joint_sat`.

---

### 26.2 Exhaustive Frozen Prover Allocation Call-Site Table (Pin `1b85fbcc301`)

Audited against both the frozen Rust crates at `1b85fbcc301` and all `alloc.vec.Vec.try_reserve_exact` / `aspis_core.r0.heap.filled` calls in the emitted `ProverAspis/Funs.lean`. Variant S2 fixes every domain and commitment dimension statically; no `try_reserve_exact` call size depends on a runtime parameter.

| Group | Frozen Rust call site (`1b85fbcc301`) | Rust element type `T` | Initial `Vec` len | Exact requested `n` (elements) | Exact byte size (`sizeof(T) × total`) | Lean predicate branch |
|---|---|---|---:|---|---|---|
| **V3** | `crates/aspis-statement/src/pool_v1/pair_forest_hiding.rs:170` | `PoolV1PairCopyRowLinkV1` (`6 B`) | `64` | `72` (`3 × 24`) | `136 × 6 B = 816 B` | `I2.StdVecTryReserveExactRows72Success` |
| **V4** | `crates/aspis-r1-cost-probe/src/host_commitment.rs:279,287` (via `crates/aspis-core/src/r0/heap.rs:7`) | `usize` (`8 B`) | `0` | `2`, `27` | `16 B`, `216 B` | `Stage57ExactAllocRequirements` (`Usize`) |
| **V4** | `crates/aspis-r1-cost-probe/src/host_commitment.rs:138` | `host_commitment::Word` (`24–32 B`) | `0` | `2`, `27` | `48–64 B`, `648–864 B` | `Stage57ExactAllocRequirements` (`Word`) |
| **V4** | `crates/aspis-r1-cost-probe/src/host_commitment.rs:142` | `[WideExact; 1024]` (`32,768 B`) | `0` | `2`, `27` | `65,536 B` (`64 KiB`), `884,736 B` (`864 KiB`) | `Stage57ExactAllocRequirements` (`WideLane`) |
| **V4** | `crates/aspis-r1-cost-probe/src/host_commitment.rs:145` (via `heap.rs:7`) | `[u8; 32]` (`32 B`) | `0` | `262,144` (`FIBRE_COUNT = 2^18`) | `8,388,608 B` (`8 MiB`) | `Stage57ExactAllocRequirements` (`Array U8 32`) |
| **V4** | `crates/aspis-r1-cost-probe/src/host_commitment.rs:38` | `Vec<M31>`, `Vec<QM31>` (`24 B`) | `0` | `4` | `96 B` each | `Stage57ExactAllocRequirements` (`Vec M31`, `Vec QM31`) |
| **V4** | `crates/aspis-r1-cost-probe/src/host_commitment.rs:22,24,25,29,44` (via `heap.rs:7`) | `M31` (`4 B`) | `0` | 18 discrete sizes in `EncodeExactSize`: `{2^k \| k < 8} ∪ {2^(18-d) \| d < 9} ∪ {2^20}` | `4 B` to `4,194,304 B` (`4 MiB`) | `Stage57ExactAllocRequirements` (`M31`) |
| **V4** | `crates/aspis-r1-cost-probe/src/host_commitment.rs:22,24,25,29,44` (via `heap.rs:7`) | `QM31` (`16 B`) | `0` | 18 discrete sizes in `EncodeExactSize`: `{1, 2, 4, 8, 16, 32, 64, 128, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 1048576}` | `16 B` to **`16,777,216 B` (`16 MiB`)** *(largest single buffer)* | `Stage57ExactAllocRequirements` (`QM31`) |
| **V5** | `crates/aspis-r1-cost-probe/src/prover.rs:435` (called at `prover.rs:344`) | `[u8; 32]` (`32 B`) | `0` | `262,144` (`FIBRE_COUNT = 2^18`) | `8,388,608 B` (`8 MiB`) | `Stage4AllocSuccess.salts_reserve` |
| **V5** | `crates/aspis-r1-cost-probe/src/host_commitment.rs:196` (via `heap.rs:7`) | `Point<M31>` (`8 B`) | `0` | `262,144` (`FIBRE_COUNT = 2^18`) | `2,097,152 B` (`2 MiB`) | `Stage4AllocSuccess.domain_points_reserve` |
| **V5** | `crates/aspis-r1-cost-probe/src/host_commitment.rs:13` | `Vec<M31>` (`24 B`) | `0` | `9` | `216 B` | `Stage4AllocSuccess.domain_levels_reserve` |
| **V5** | `crates/aspis-r1-cost-probe/src/host_commitment.rs:215,224` (via `heap.rs:7`) | `M31` (`4 B`) | `0` | 9 discrete sizes `2^(18 - d)` (`d < 9`: `1024`..`262144`) | `4,096 B` to `1,048,576 B` (`1 MiB`) | `Stage4AllocSuccess.domain_level_m31_reserve` |
| **V6** | `crates/aspis-r1-cost-probe/src/weights.rs:352` (`n = 1024 = 2^10`) and `host_commitment.rs:22,24,25,29` (via `heap.rs:7`, called from `prover.rs:477`) | `WideExact` (`32 B`) | `0` | 17 discrete sizes in `EvalExactSize`: `{1, 2, 4, 8, 16, 32, 64, 128, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144}` | `32 B` to `8,388,608 B` (`8 MiB`) | `Stage8ExactAllocRequirements` (`WideExact`) |
| **V6** | `crates/aspis-r1-cost-probe/src/prover.rs:435` (called at `prover.rs:479`) | `[u8; 32]` (`32 B`) | `0` | `262,144` (`FIBRE_COUNT = 2^18`) | `8,388,608 B` (`8 MiB`) | `Stage8ExactAllocRequirements` (`Array U8 32`) |

*Precision note on `n = 1` (`AUDIT-B15` Probe B3)*: `AUDIT-B15.md` Probe B3 treated `WideExact` at `n = 1#usize` as unused. Direct inspection of `crates/aspis-r1-cost-probe/src/host_commitment.rs:24-25` shows that `EncodingDomain::evaluate` starts with `coefficients.len() = 256` at `depth = 0` and halves on each recursion (`256 → 128 → 64 → 32 → 16 → 8 → 4 → 2 → 1`). At `depth = 7`, `coefficients.len() = 2`, so `even = filled(2 / 2, T::ZERO)` and `odd = filled(even.len(), T::ZERO)` genuinely request `n = 1` for `M31`, `QM31`, and `WideExact`. By contrast, `0`, `3`, `5..7`, `9..15`, `256`, `512`, `524,288`, and all non-powers of two (as well as `1,048,576` for `WideExact`) are genuinely never requested and are excluded from `EvalExactSize` and `EncodeExactSize`.

---

### 26.3 Joint Satisfiability, Strict Narrowing, Refutability, and `B15-1` / `B15-2` Wording Fixes

1. **Exact-size joint consistency and strict-narrowing witness** (`honestProverAllocSucceeds_joint_sat`, `proofs/end-to-end/E2ETheoremB6AbortCapped.lean:1013-1144`, `5` axioms):
   - Defines `exactOnlyTryReserveModel`, succeeding preserving contents solely on the 21 discrete sizes `{2, 4, 9, 27, 72} ∪ EncodeExactSize` and returning `.fail .panic` on every other size.
   - Proves simultaneously:
     - `HonestProverAllocSucceedsParam (@exactOnlyTryReserveModel)` (all four V3–V6 fields);
     - `I2.StdVecTryReserveExactContents (@exactOnlyTryReserveModel)`;
     - success on `262,144#usize` `[u8; 32]` salts;
     - failure on unused in-range sizes `0#usize`, `3#usize`, `256#usize`, `512#usize`, `524288#usize` and oversized `1048577#usize`;
     - **strict refutation** of the prior interval-bounded `Stage57AllocationRequirements` (at `QM31`, `3#usize`) and `Stage8AllocationRequirements` (at `WideExact`, `512#usize`), machine-checking that `HonestProverAllocSucceeds` is strictly weaker than on `7aab14e98e0`.
2. **Refutability witness** (`honestProverAllocSucceeds_refutable`, `E2ETheoremB6AbortCapped.lean:1151-1173`, `5` axioms):
   - Preserved unchanged: both a panicking allocator (`.fail .panic`) and an OOM allocator (`ok (.Err err, v)`) satisfy `I2.StdVecTryReserveExactContents` while refuting `HonestProverAllocSucceedsParam`.
3. **Conditional non-vacuity witness** (`nonvacuity_theoremB6_conditional`, `E2ETheoremB6ConditionalNonVacuity.lean:1972-2504`, `114` axioms):
   - Recompiled directly against the narrowed `HonestProverAllocSucceeds`.
4. **Docstring and ledger wording fixes (`AUDIT-B15` B15-1 and B15-2)**:
   - Replaced every `"small allocations"` phrasing in `E2ETheoremB6AbortCapped.lean`, `E2ETheoremB6.lean`, and `E2ETheoremB6ConditionalNonVacuity.lean` with exact finite client-prover allocation sizes (`816 B` for V3 up to `16,777,216 B` = `16 MiB` for `1,048,576 × 16 B` `QM31`).
   - Replaced the stale `"Zero Unadopted Premises"` / `"zero unadopted premises"` header and docstring at `E2ETheoremB6ConditionalNonVacuity.lean:1958,1960` with `"One Explicit Non-Adopted Premise hAlloc : HonestProverAllocSucceeds, Zero Unadopted-Hidden Premises"`.
   - Corrected the `contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents` description in Sections 24.3 and 25.4 above (`SOUND-LEDGER.md:2849,2986`) to state that it preserves `v'.val = v.val` on any non-panicking Aeneas return `Result.ok (r, v')` (covering both Rust `Ok(())` and `Err(TryReserveError)`), with no success claim.

---

### 26.4 Single-File Capped Compile Receipts and `#print axioms` Audit (`e2e-allocsizes`, 19 December 2026)

Every module below compiled singly with `lake env lean -j3 -M7000` inside a dedicated Linux x86_64 cgroup scope (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `swaps=0`) against the pinned objects of base revision `7aab14e98e0` on the frozen HVZK release pin `1b85fbcc301`.

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | SHA-256 (prefix 16) | `#print axioms` summary |
|---|---:|---:|---:|---:|---|---|
| `E2EExactAllocStage8` | 0 | 24.70 | 6,217,516 | 0 | `61ecc7f8023071cb` | `stage8_exits_settled_exact` (10), `prove_from_semantics_eq_closedOpening6_sameRun_exact` (14): 0 forbidden |
| `E2EExactAllocStage57Core` | 0 | 12.07 | 5,152,432 | 0 | `b836574f89a8022c` | `encoding_domain_encode_total_gen_exact` (5), `encode_lanes_total_exact` (9), `stage5_exec_forward_exact` (17), `stage6_c2_commit_step_exact` (9): 0 forbidden |
| `E2EExactAllocStage57` | 0 | 13.96 | 5,171,764 | 0 | `2269974afd3c0056` | `stages5to7_to_stage8_values_clean_exact` (17), `stage5_entry_relation_of_payment_exact` (22), `s57EncodeC2_eq_encodeC223_exact` (9): 0 forbidden |
| `E2EExactAllocJoinMid` | 0 | 4.23 | 4,996,872 | 0 | `cc533912e400d7f5` | `stage5_entry_for_row_exact` (24), `semanticCode_row_eq_exact` (24), `semantic_success_columns_row_exact` (19), `s57_stage7_eq_row_exact` (24): 0 forbidden |
| `E2EExactAllocJoin` | 0 | 26.75 | 6,195,768 | 0 | `5934a9f04b7dc898` | `attempt_outcome_target_quick_allSlots_exact` (27), `emittedRetryReplyAndStore_eq_model_quick_allSlots_exact` (27): 0 forbidden |
| `E2EExactAllocWallet` | 0 | 6.63 | 5,724,148 | 0 | `e07b1b0c15d683d5` | `emittedRetryReplyAndStoreGen_eq_modelStore_exact` (27), `Femitted_eq_FmodelAllSlots_exact` (27), `oneCall_live_step_general_exact` (27), `Fwallet_fresh_nz_step_exact` (28): 0 forbidden |
| `E2ETheoremB6AbortCapped` | 0 | 16.66 | 6,758,244 | 0 | `97aff0d83ad80648` | `stdTryFromSliceArrayRow_of_aeneas` (3), `stdVecIntoIterU16_of_aeneas` (3), `hrev_of_revBits_b6` (3), `hRevSpec_of_revBits_b6` (4), `mkGuardLibraryRows2_b6` (8), `cappedCanonicalProgram_progReadsBounded` (59), `cappedCanonicalProgram_eval_eq` (59), `driver4_sha_budget_le_of_toOwnDriver6` (68), `honestProverAllocSucceeds_iff_param` (6), `honestProverAllocSucceeds_joint_sat` (5), `honestProverAllocSucceeds_refutable` (5), `honestWalletStepContract_of_allocSucceeds` (28), `honest_note_theft_b6_bounded` (44), `e2e_pool_honest_note_theft6_imp_contract` (75): 0 forbidden |
| `E2ETheoremB6` | 0 | 8.11 | 6,567,324 | 0 | `c92d8e5062db08b6` | `AspisE2E.TheoremB6.theoremB6_unified`: **114 axioms**; `AspisE2E.TheoremB6.theoremB6_inMemory`: **114 axioms** (`propext`, `choice`, `Quot.sound`, 111 frozen Aeneas externals); 0 forbidden |
| `E2ETheoremB6AllocObstruction` | 0 | 5.81 | 6,568,860 | 0 | `08f7a641d5968ed9` | All 10 obstruction/model theorems unchanged (2–18 axioms each): 0 forbidden |
| `E2ETheoremB6ConditionalNonVacuity` | 0 | 19.78 | 6,776,844 | 0 | `9412ecb8ddc0932e` | `uploadOracleLaw_H0_pos` (3), `uploadSeedLaw_H0_pos` (3), `unifiedSeedMass_H0_pos` (3), `stdRows3_opaque_externals_obstruction` (3), `witnessUadvCond_strict_query_lower_bounds` (59), `driver_sevenRoundCond_visible` (68), `nonvacuity_theoremB5_conditional` (114), `nonvacuity_theoremB6_conditional` (114), `theoremB6_inMemory` (114), `theoremB6_unified` (114): 0 forbidden |

Forbidden-axiom check across `theoremB6_unified`, `theoremB6_inMemory`, and all ten compiled modules above: `sorryAx` = `0`, `Lean.ofReduceBool` = `0`, `Lean.trustCompiler` = `0`, `ValidWithdrawal*` = `0`, `Completeness*` = `0`, `SameHashBytes` = `0`, `ClaimsBoxOK` = `0`.

## 26. Witness signatures after the final audit

Before the repair, the V6 to V9 examples applied A5 and B6 with the old
`SourceStart` record. V7 assumed vector conversion and the initialisation
body. V8 and V9 assumed the body and used completeness rows for conversion.
The B6 examples assumed a syntactic read bound on loaded programs, four
older allocation conditions and five library conditions.

After the repair, V6 assumes `SourceStartClean`, and V7 to V9 construct it
from the initial state and the first transaction. Each example passes the
adopted vector preservation and signed copy readback rows. B6 uses the
capped driver and the proved 1,587 read bound, the adopted bit reversal
row and the explicit `HonestProverAllocSucceeds` premise. V8 uses six
verifier rows solely for its witness conclusions. The conditional B6
example shares the capped driver lemmas with V7. The conditional statements
and the headline assumptions are unchanged.

The focused checks passed, including both conditional examples. This repairs
the applications of the theorems. Audits B6, B8 and B9 still rule out the
respective historical examples. V7 has no demonstrated committed withdrawal.
The seven-round examples remain conditional on `ValidWithdrawalExecutes`
and retain the limitations of finding F-4.

---

## 27. Final-audit repairs: sharp release bounds (F-3), clean replay (F-1), and `1b85fbcc301` translation recipe (F-2)

Branch `e2e-final-repair` repairs findings F-1, F-2, and F-3 of `AUDIT-FINAL.md` against the single frozen HVZK release pin `1b85fbcc3012a1ca8d856d671a4f215c82cd5d79`, without adding any `sorry`, `native_decide`, custom Lean `axiom`, or new soundness premise, and without shrinking the adversary, the work budget, `k`, `NU`, or changing the work metric.

### 27.1 F-3: Before/after statements, exact bounds, and event comparison

#### Before / after statements (`AGENTS.md` §3)

1. **`AspisE2E.TheoremA.theoremA5`** (`proofs/end-to-end/E2ETheoremA5.lean`):
   - *Before* (`6635ac3c7ef`): `TheoremA5Statement` concluded seven conjuncts (nullifier `Nodup`, native vault shape/rent, verifier program-ID binding, the rounded bound `((Q + k) / 2^100) + kappa(Q + 1111k) + epsP2Coll(Q_P_tot)`, the rounded bound `((Q + k) / 2^100) + epsP2Coll(Q_P_tot)`, and tracked/universal `PathLedger` derivations). At `Q = 2^64, k = 2^20`, the rounded linear bound equals `1.455191522837 × 10^-11 > Q / 2^100` (`100 - 8.201 × 10^-14` bits, strictly below `Q / 2^100`).
   - *After* (`e2e-final-repair`): every premise, quantifier, carrier, failure event (`TheoremA3Bad`), domain (`domV D d adv k`), and all seven prior conclusions remain unchanged. An eighth conclusion conjunct retains the verifier's unrounded campaign bound directly from `rust_exact_sound`:
     ```lean
     campaignMass (domV D d adv k) g
       (TheoremA3Bad D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
         pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs natives) ≤
       exactSoundCost Q k + epsP2Coll Q_P_tot
     ```

2. **`AspisE2E.TheoremB6.theoremB6_unified` and `theoremB6_inMemory`** (`proofs/end-to-end/E2ETheoremB6.lean`, backed by `proofs/end-to-end/E2ETheoremB6WalletBound.lean`):
   - *Before* (`6635ac3c7ef`): both theorems concluded seven conjuncts, bounding `badMass5` by `b5ExactBound` (summing `(Q + kV) / 2^100` for F1 and `(b.work + b.submissions + b.calls) / 2^100` for F2 after absorbing the `10^-5` oracle-domain escape charge into the discarded `walletMarginB5 b`), giving `2.95586 × 10^-11` (`98.9776` bits at `b.work = 2^64, k = 2^20, NU = 2^20`).
   - *After* (`e2e-final-repair`): every premise (including zero unadopted-hidden premises and the single explicit non-adopted premise `hAlloc : HonestProverAllocSucceeds`), every quantifier, adversary class, budget `b`, `k`, `NU`, `unifiedBad5`, and all seven prior conclusions remain unchanged. `E2ETheoremB6AbortCapped.lean` is split cleanly with `E2ETheoremB6WalletBound.lean`, which retains the net linear F2 wallet term after charging oracle-domain escape:
     ```lean
     def theftSha6 (b : HonestCall.Budget) : ℚ :=
       (b.work + b.submissions + b.calls : ℚ) / (2 : ℚ) ^ 100 - walletMarginB5 b +
         ((1 : ℚ) / 10 ^ 5) *
           ((((b.work + 1526 * b.calls : Nat) : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ)) / (2 : ℚ) ^ 100)
     ```
     (`wallet_coefficients` proves `theftSha6 b = (28565 * b.work + 301868 * b.submissions + 965383 * b.calls) / (10^6 * 2^100)`). Both `theoremB6_unified` and `theoremB6_inMemory` append an eighth conclusion conjunct:
     ```lean
     badMass5 ≤ b6SharpBound NU Q_P_f1 QA Q_P_theft t Q_hkdf (seen s0).card b
     ```
     where `b6SharpBound` sums `exactSoundCost (b.work + honestCallShaCap * b.calls) b.submissions + epsP2Coll Q_P_f1` with `theftSha6 b + epsB4 NU (QA + 101 * b.submissions) + epsP2Coll Q_P_theft + epsHKDFKeyIndepSha256 NU t Q_hkdf + freshNzFailBound b.calls (seen s0).card`.

#### Exact release numbers (`proofs/end-to-end/E2ETheoremB6Release.lean`)

All rational inequalities below are machine-checked in Lean (`E2ETheoremB6Release.a5_release` and `b6_release`, 3 Lean core axioms, 0 forbidden) at the full release budgets `Q = b.work = 2^64`, `k = b.calls = b.submissions = 2^20`, `nPre = nCamp = 2^19`, `NU = 2^20`, `nNotes = 2^20`, `QA = Q_P_adv = t = Q_hkdf = 2^64`, and `Q_P_hon = 2^30`:

| Bound / Component | Exact value (decimal) | Binary exponent | Bits (`log2(Q / bound)`) | Lean check |
|---|---:|---:|---:|---|
| `theoremA5` old rounded `(Q + k)/2^100 + epsP2Coll` | `1.455191522837 × 10^-11` | `2^-36.000000` | `100 - 8.201 × 10^-14` (`> Q / 2^100`) | `a5_release` |
| **`theoremA5` sharp `exactSoundCost + epsP2Coll`** | **`8.24275048217 × 10^-13`** | **`2^-40.141939`** | **`104.141939`** (`< Q / 2^104`) | `a5_release` |
| `theoremB6_*` F1 `exactSoundCost (b.work + 28424750·k) k` | `8.24276380048 × 10^-13` | `2^-40.141937` | `104.141937` | — |
| `theoremB6_*` F2 `theftSha6 b` | `4.15675458499 × 10^-13` | `2^-41.129612` | `105.129612` | `wallet_coefficients` |
| `theoremB6_*` F2 `epsHKDFKeyIndepSha256(2^20, 2^64, 2^64)` | `4.54747350887 × 10^-13` | `2^-41.000000` | `105.000000` | — |
| `theoremB6_*` F1/F2 `epsP2Coll`, `epsB4`, `freshNzFailBound` (`seen ≤ 2^80`) | `≤ 6.4623485 × 10^-27` | `≤ 2^-87.0000` | — | — |
| **`theoremB6_*` sharp `b6SharpBound` (`t = Q_hkdf = 2^64`, any `seen ≤ 2^80`)** | **`1.69469918943 × 10^-12`** | **`2^-39.102108`** | **`103.102108`** (`< b.work / 2^103`) | `b6_release` |
| *Alt: `b6SharpBound` under `t + Q_hkdf = 2^64` (`seen ≤ 2^80`)* | `1.46732551400 × 10^-12` | `2^-39.309545` | `103.309545` | — |

The old rounded union bound dropped below 100 bits because both the F1 verifier term (`0.056644 · b.work / 2^100`) and the F2 wallet term (`0.028565 · b.work / 2^100`) had been rounded up to `1 · b.work / 2^100` before adding them. Merging the two rounded `1/2^100` terms alone would still have left `(1 + 1/32) · 2^64 / 2^100` (`99.956` bits) because of the `2^-41` HKDF-PRF term at `NU = 2^20, t = Q_hkdf = 2^64`; retaining the proved unrounded F1 and F2 bounds clears 100 bits by more than `3.10` bits while keeping the honest union bound intact.

#### Event-comparison analysis (`proofs/end-to-end/E2EExtractionEventProbe.lean`)

`E2EExtractionEventProbe.lean` compares F1's `BadExtractV` and F2's `FreshFailureC` at the shared extraction interface (`extF D c`):
- `fresh_iff` proves that on a common journal `J` and coins `c`, `FreshFailureC` is `nodeFails D (cTbl J (pos + 1), (pub, true)) c` restricted to parsed, fresh accepted submissions (`s ∉ deliveredBook` and `s ∉ ownBook`).
- `rust_iff` proves that on the real campaign, `BadExtractV` is `nodeFails` on `campaignRunsV` at the actual ghost log, with no freshness test or delivered-book exclusion.
- `node_without_fresh` constructs a synthetic journal where `nodeFails` holds without `FreshFailureC` (an unparseable empty statement; because the verifier rejects empty statements, this separates the journal predicates without supplying a reachable campaign).
- At the campaign level, `TheoremA3Bad` and `poolTheftWin` are genuinely distinct events: an adversary can trigger `TheoremA3Bad` on a non-honest note without touching any honest user, and an adversary can trigger `poolTheftWin` while witness extraction succeeds (`¬ BadExtractV` and `¬ TheoremA3Bad`) via key recovery (`epsB4`/`epsHKDF`) or a Poseidon2 collision (`epsP2Coll`). Furthermore, F1 evaluates `BadExtractV` on the real execution log whereas F2 bounds `FreshFailureC` in the HVZK-simulated oracle table after replacing honest wallets with witness-free simulations (paying `theftSha6`). The union bound over `exactSoundCost` and `theftSha6` therefore remains both sound and above 103 bits.

---

### 27.2 F-1: Clean coherent replay from an empty object directory (`1b85fbcc301` objects only)

All 13 targets (`E2ETheoremA5`, `E2ETheoremB6`, `E2ETheoremA5ConditionalNonVacuity`, `E2ETheoremB6ConditionalNonVacuity`, `E2ETheoremB6Release`, `E2EExtractionEventProbe`, and all V6–V9 witnesses) were replayed from an empty object directory against the single pinned `1b85fbcc301` object set only (zero stacked or legacy `LEAN_PATH` directories). Every module compiled singly with `lake env lean --root=src -j1 -M7000 -DElab.async=false` inside `systemd-run --user --scope --quiet -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 -p TasksMax=256`, at most two Lean processes concurrently.

Pinned root and integrity hashes verified before and after replay:
- Lean toolchain: `v4.36.0-rc2` (`b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`, binary SHA-256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`).
- Pinned `1b85fbcc301` base manifests: `STAGED.sha256` `9d56fa68d2f56301983580e75b5639bd1dbc19c8b9e63ae92fc9998842e234ff`, `OBJECTS.sha256` `6d72200855c30a2e7876c3527269c5f7186972706f6483d7cf31399cc2c35957` (all `9,569` base modules verified byte-identical to both manifests; `base.tsv` SHA-256 `ad268d01ac9cadae614622d15a9ed24ad5e493b54976fba752429fc04861336d`).
- Recorded `LEAN_PATH` roots (`roots` SHA-256 `80fa45a74ec5c99bcc16cec99ecee782d8d99aa99ce184adf53ddc7dbcd5abd2`): empty clean overlay `objects`, pinned `1b85fbcc301` `objects`, pinned Aeneas `aeneas-direct` (`0d21a9ec...` + `aeneas-discriminant.diff`), and the 8 pinned Lake package object directories (`build/base/PINS.tsv`).
- Complete replay receipt ledger (`receipts.tsv` SHA-256 `9abfb2ad284cc36fcac7c4ce61e12cccec2c50e4a87c0c3097412888a8abb0e4`): **`1,133 / 1,133` dirty modules PASS (`exit=0`)**, `0` failures, `0` duplicates, `0` swaps, summed wall `4,213.25 s`, max single-module wall `170.96 s` (`E2EPortHM1Funs`), peak single-module RSS **`7,182,804 KiB` (`6.85 GiB`, `E2EConditionalSevenRound`)**, total new `.olean` size `784.41 MiB`, total build-host workspace disk `2.8 GiB` (well below the `30 GiB` limit).

| Target module | Total closure | Pinned `1b85fbcc301` base | Dirty/overlay compiled | Status | Sum wall (s) | Peak RSS (KiB) | Swaps | New `.olean` (MiB) |
|---|---:|---:|---:|---|---:|---:|---:|---:|
| **`E2ETheoremA5`** (`theoremA5`) | `6,161` | `5,539` | `622 / 622` | **PASS (`exit=0`)** | `2,379.21` | `6,083,952` (`E2EPortHL5Accts`) | `0` | `535.42` |
| **`E2ETheoremB6`** (`theoremB6_unified`, `theoremB6_inMemory`) | `10,638` | `9,539` | `1,099 / 1,099` | **PASS (`exit=0`)** | `4,004.02` | `7,152,964` (`E2ETheoremB6WalletBound`) | `0` | `721.89` |
| **`E2ETheoremA5ConditionalNonVacuity`** | `10,681` | `9,563` | `1,118 / 1,118` | **PASS (`exit=0`)** | `4,111.11` | `7,152,964` (`E2ETheoremB6WalletBound`) | `0` | `758.92` |
| **`E2ETheoremB6ConditionalNonVacuity`** | `10,693` | `9,569` | `1,124 / 1,124` | **PASS (`exit=0`)** | `4,161.76` | `7,182,804` (`E2EConditionalSevenRound`) | `0` | `772.78` |
| `E2ETheoremB6Release` | `10,639` | `9,539` | `1,100 / 1,100` | **PASS (`exit=0`)** | `4,007.83` | `7,152,964` (`E2ETheoremB6WalletBound`) | `0` | `722.22` |
| `E2EExtractionEventProbe` | `10,639` | `9,539` | `1,100 / 1,100` | **PASS (`exit=0`)** | `4,007.45` | `7,152,964` (`E2ETheoremB6WalletBound`) | `0` | `722.21` |
| `E2ETheoremA5WitnessV7` / `V8` / `V9` | `10,647`–`10,649` | `9,539` | `1,108`–`1,110` | **PASS (`exit=0`)** | `4,044`–`4,056` | `7,152,964` | `0` | `733`–`739` |
| `E2ETheoremB6WitnessV6` / `V7` / `V8` / `V9` | `10,652`–`10,658` | `9,545` | `1,107`–`1,113` | **PASS (`exit=0`)** | `4,045`–`4,081` | `7,152,964` | `0` | `733`–`746` |

Selected single-module clean-replay receipts:

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (12) | Clean `.olean` SHA-256 (12) |
|---|---:|---:|---:|---:|---|---|
| `E2ETheoremA5` | `0` | `3.10` | `5,726,284` | `0` | `f71476ae5bcf` | `24a7abe3e8fa` |
| `E2ETheoremB6AbortCapped` | `0` | `11.91` | `7,133,636` | `0` | `c1c5fb0e16b5` | `26b152bcf8f0` |
| `E2ETheoremB6WalletBound` | `0` | `14.15` | `7,152,964` | `0` | `a93f9aba74e2` | `d41e1ac27ea0` |
| `E2ETheoremB6` | `0` | `6.79` | `7,076,896` | `0` | `27d321716521` | `145c04324dd8` |
| `E2ETheoremB6Release` | `0` | `3.81` | `6,659,552` | `0` | `e64b38b08091` | `c40b824d83a8` |
| `E2EExtractionEventProbe` | `0` | `3.43` | `6,998,248` | `0` | `c12f069fc36b` | `3bc8e34e9a87` |
| `E2ETheoremA4WitnessV6` | `0` | `4.26` | `5,769,008` | `0` | `1ea844ab02a5` | `8277946421d0` |
| `E2ETheoremA5WitnessV7` | `0` | `4.57` | `7,024,108` | `0` | `a698659a5ccf` | `6ef859064893` |
| `E2ETheoremB6WitnessV7` | `0` | `7.83` | `7,067,660` | `0` | `0b97a3ee0a89` | `8269ae9a7aa3` |
| `E2EConditionalDriverSupport` | `0` | `8.93` | `7,070,428` | `0` | `a253290ec24f` | `9ce240d39421` |
| `E2EConditionalSevenRound` | `0` | `13.08` | `7,182,804` | `0` | `d85114a2716a` | `2c2d453042ec` |
| `E2ETheoremA5ConditionalNonVacuity` | `0` | `16.75` | `7,146,656` | `0` | `e48ff65f19dc` | `8a12d69abd74` |
| `E2ETheoremB6ConditionalNonVacuity` | `0` | `7.12` | `7,113,300` | `0` | `e9a277617da4` | `48ea0b9554bb` |

Programmatic `#print axioms` (`Lean.collectAxioms`) audit run directly on the clean replay object directory (`exit=0`, wall `3.64 s`, peak RSS `6,994,680 KiB`, `0` swaps):
- `AspisE2E.TheoremA.theoremA5`: `89` axioms (`0` forbidden, `0` unexpected).
- `AspisE2E.TheoremB6.theoremB6_unified`: `114` axioms (`0` forbidden, `0` unexpected).
- `AspisE2E.TheoremB6.theoremB6_inMemory`: `114` axioms (`0` forbidden, `0` unexpected).
- `AspisE2E.TheoremA5ConditionalNonVacuity.nonvacuity_theoremA5_conditional`: `89` axioms (`0` forbidden, `0` unexpected).
- `AspisE2E.TheoremB6ConditionalNonVacuity.nonvacuity_theoremB6_conditional`: `114` axioms (`0` forbidden, `0` unexpected).
- `AspisE2E.ReleaseBounds.{wallet_coefficients,a5_release,b6_release}`: `3` axioms each (`propext`, `Classical.choice`, `Quot.sound`; `0` forbidden).
- `AspisE2E.ExtractionEventProbe.{fresh_iff,node_without_fresh}`: `3` axioms each; `rust_iff`: `19` axioms (`0` forbidden, `0` unexpected).

---

### 27.3 F-2: Reproducible `1b85fbcc301` translation recipe and source alignment

On branch `e2e-final-repair` (without altering `main` or the historical `build/proofs/frozen-pin/pin/packages/*/SHA256SUMS` files):
1. All 51 pre-`1b85fbcc301` Rust source files and `build/proofs/emission/config/verifier.json` were aligned to `1b85fbcc301` (`git diff 1b85fbcc301 HEAD -- crates programs xtask build/proofs/emission/config proofs/extracted build/proofs/frozen-pin/pin/packages/client-quick/src/ProverAspis` is empty).
2. Committed `build/proofs/emission/HVZK-SHA256SUMS` (all 18 Lean inputs of the closure at `1b85fbcc301`), `export-hvzk.sh`, updated `run_all.sh`, `verify-hvzk.py`, and updated `build/proofs/emission/README.md` and `page-wrapper/README.md`.
3. Added `ASPIS_TOOL_HASHES=record` mode to `build/proofs/emission/page-wrapper/emit.sh`, matching `emit_onchain.py` and `client_emit.py`, so an outsider running freshly compiled Charon/Aeneas binaries records translator digests without bypassing checks manually.
4. Documented and verified that `proofs/extracted/page-wrapper/WrapD/{TypesExternal,FunsExternal}.lean` are hand-authored bridge modules forwarding to `ProverAspis` and declaring zero Lean axioms (`verify-hvzk.py` checks both files for `axiom` declarations and checks their digests against `HVZK-SHA256SUMS`).
5. **End-to-end regeneration receipt**: `run_all.sh` ran against the exported `1b85fbcc301` archive with `ASPIS_TOOL_HASHES=record` on the Linux x86_64 build host (`exit=0`, wall `852.96 s`, peak RSS `2,755,060 KiB` / `2.63 GiB`, `0` swaps). `verify-hvzk.py` output `ALL 18 INPUTS BYTE-IDENTICAL (14 generated, 2 shared, 2 hand-authored)`, matching `HVZK-SHA256SUMS` and `1b85fbcc301` byte-for-byte across all 18 files (`AspisX1` × 4, `AspisX2` × 4, `ProverAspis` × 4, `WrapD.{Types,Funs}` × 2 generated; `AspisShared` × 2 shared; `WrapD.{TypesExternal,FunsExternal}` × 2 hand-authored zero-axiom bridges).

---

## 28. Legacy SPL Token End-to-End Soundness and Owner Adoption of `SPL-R1`–`SPL-R5` (20 December 2026)

On 20 December 2026, following independent re-audit `AUDIT-SPL-3` (`PASS-WITH-SCOPE`, `docs/end-to-end/AUDIT-SPL-3.md`) and cleanup of `SPL3-F1` at `75d0c833083` on branch `e2e-spl2`, the owner adopted all five legacy SPL Token runtime rows (`SPL-R1` through `SPL-R5`) for V1 end-to-end soundness on the frozen HVZK pin `1b85fbcc3012a1ca8d856d671a4f215c82cd5d79`.

### Adopted SPL runtime rows (owner, 20 December 2026)

| Row ID | Lean symbol (`proofs/end-to-end/E2ESplRows.lean`) | Classification | Scope and boundary |
|---|---|---|---|
| `SPL-R1` | `AspisE2E.Spl.SignedCopyTwoCpiReadbackRow32` | **ADOPTED (owner, 20 Dec 2026)** | Agave `4.2.1` post-CPI readback for `account_write::invoke_signed_copy_two_v1` and `account_write::invoke_copy_v1` on committed Pool roots. |
| `SPL-R2` | `AspisE2E.Spl.TokenCpiOwnerWriteRow` | **ADOPTED (owner, 20 Dec 2026)** | Agave `4.2.1` System program (`ix.program_id = system`, `system ≠ token`, `pool ≠ token`) non-owner write exclusion and `SafeAuthorityOwner` preservation via `SystemSafeOwnerIx` and empty-data `allocate; assign(token)`. |
| `SPL-R3` | `AspisE2E.Spl.SplTokenProgramPoolCpiRow` | **ADOPTED (owner, 20 Dec 2026)** | Legacy `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA` semantics for tags `18` (`InitializeAccount3`) and `12` (`TransferChecked`) on Pool CPIs, preserving `SafeAuthorityOwner` and narrowed on clause (b) by `SafeAuthorityOwner` and non-signer `sv.authority`. |
| `SPL-R4` | `AspisE2E.Spl.NonPoolSplTokenCustodyRow` | **ADOPTED (owner, 20 Dec 2026)** | Combined Agave owner-write and legacy `Tokenkeg` authority-signer custody on committed non-Pool roots (`NoPool44`), narrowed to `SafeAuthorityOwner` vaults (`sv.authority ≠ system`, `sv.authority ≠ incinerator`); includes 256-bit SHA-256 cross-program PDA / `create_with_seed` non-collision scope (`SPL3-S1`). |
| `SPL-R5` | `AspisE2E.Spl.RootPdaNonSignerRow` | **ADOPTED (owner, 20 Dec 2026)** | Agave top-level transaction Ed25519 signature provenance excluding canonical off-curve Pool PDAs from root `is_signer = true` flags. |

### Explicit scope conditions (`AUDIT-SPL-3`)

1. **Legacy `Tokenkeg` only (`SPL3-S3`):** The Rust Pool program and all `E2ESpl*` theorems cover legacy SPL Token (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`) only; Token-2022 accounts and extensions fail closed in Rust and lie outside scope.
2. **SHA-256 PDA non-collision scope (`SPL3-S1`):** Adopting `SPL-R4` includes 256-bit SHA-256 second-preimage resistance against cross-program PDA (`X ≠ pool`) and `create_with_seed` collisions for System-owned `sv.authority` (matching native SOL's `NonPoolVaultCustodyRow`), with `system = solana_sdk_ids.system_program.id` enforced by `rows.systemId`.
3. **Four pre-genesis deployment premises (`SPL3-S2`):** Because 14-account `AS8I` does not pass `sv.authority` as an `AccountInfo`, `as8i_spl_establishes_full_valid_and_shape` and the `*_from_as8i_genesis` headline theorems take four explicit pre-genesis inputs: a committed single-instruction 14-account `AS8I` inside `(fullTs H).take nPre`, `(initTx.1.before sv.authority).copied_owner = system`, `sv.authority ≠ system`, and `sv.authority ≠ incinerator`.
4. **Explicit non-adopted prover allocation premise:** `HonestProverAllocSucceeds` remains an explicit non-adopted premise on `theoremB6_SPL_unified*` and `theoremB6_SPL_inMemory*` (owner, 19 Dec 2026), matching native-SOL `theoremB6_*`; `theoremA5_SPL*` carries zero non-adopted premises.

### Statement preservation and single-file recompilation receipts (`e2e-spl2`)

Marking `SPL-R1`–`SPL-R5` adopted updated docstrings, comments, `docs/end-to-end/SPL-ROWS-PROPOSED.md` (filename retained to preserve links from `AUDIT-SPL*.md`), `docs/end-to-end/SPL.md`, and this ledger with **zero statement changes** to any definition or theorem. All nine `E2ESpl*` modules were recompiled single-file from an empty object directory against the pinned `1b85fbcc301` and native-SOL landing objects inside per-module capped scopes (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `TasksMax=256`, `Lean 4.36.0-rc2`, `-j1 -M7000 -DElab.async=false`), with exit status `0`, `0` warnings, and `0` swaps (detailed per-module SHA-256, wall time, and peak RSS table in `docs/end-to-end/SPL.md` §5; peak RSS `7,075,544 KiB` in `E2ESplNonVacuity`).

Unchanged `#print axioms` / `Lean.collectAxioms` audit (`0` forbidden axioms, `0` unexpected axiom modules):
- `AspisE2E.Spl.theoremA5_SPL` and `theoremA5_SPL_from_as8i_genesis`: **`89`** axioms (`104.141939` bits at `Q = 2^64, k = 2^20`).
- `AspisE2E.Spl.theoremB6_SPL_unified`, `theoremB6_SPL_unified_from_as8i_genesis`, `theoremB6_SPL_inMemory`, and `theoremB6_SPL_inMemory_from_as8i_genesis`: **`114`** axioms (`103.102108` bits at `releaseBudget`).
- `AspisE2E.Spl.nonvacuity_theoremA5_SPL_conditional`: **`89`** axioms; `nonvacuity_theoremB6_SPL_conditional`: **`114`** axioms; `spl_rows_jointly_satisfiable_unconditional` and `spl_rows_jointly_satisfiable_concrete`: **`17`** axioms each.
