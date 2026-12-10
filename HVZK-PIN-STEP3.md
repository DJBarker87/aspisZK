# HVZK Pin — Step 3 (`hvzk3`)

- **Branch:** `codex/hvzk-pin-20261209` (pushed to `archive` only; `main` untouched).
- **Base:** `e8b9f0a16db` (Step 2 cone record). Step 3 commits: `4ebfd261c31` (tasks 1–2), then the pole-free model commit and the record commit that contains this file.
- **Build:** `BUILD_USER@BUILD_HOST`, `OFFLOADS/hvzk3-20261210` (sources `src/`, overlay objects `objects/`, receipts `receipts/`). Complete HVZK cone root `OFFLOADS/hvzk2-20261209/cone-root/objects` is read-only and second on `LEAN_PATH`; the overlay is first. All rebuilt modules have flat top-level names, so no top-level directory (`R0P/`, `AspisX1/`) needed copying.
- **Scope of this record:** what is proved and compiled in Step 3. No Rust source changed (so no re-emission, no `cargo` run, no SBF/LiteSVM run); the full 10,212-module replay and the full `make_pn_audit` release audit are still owed (Stage 3.5 of the Step 2 plan).

## 0. Status in one table

| Obligation (Step 3 task) | State |
|---|---|
| 1. Emitted total helper refines `R0P.HvzkModel.totalHelper` for every `chi`; `build_pool_v1_pair_forest_copy_helper_v1` returns `.ok (.Ok hv)` for every canonical `(lam, chi)` | **PROVED** (§2) |
| 2. Helper stage never returns `.error .activePole`; `helperClearAllSlots23` retired; sort/dedup parameters dropped | **PROVED / RETIRED** (§3). `R2LJoinNoPoleCounterexample` is kept (a fixed, compiling module; no callers need it removed). |
| 3a. Drop the `¬ poleTC45` guard and `helperClear23` premises in the one-spend headline | **DONE for `privacy_one_spend_final` and `privacy_one_spend_final_quick`** (statements changed). **NOT DONE** for `ValidCovered44` text and for the `OriginalHypotheses` / `StatementHypotheses` field shapes used by `V1PrivacyHeadlines` (they are tautological premises now, §4.3). |
| 3b. `PoleCut45` empty; remove the `1/2^108` pole term from the bounds | **DONE for the one-spend and V1 headlines as new `_np` theorems (Step 3b, section 11); the superseded statements keep the older, looser bound.** Pole events proved empty (`poleTC45_false`, `poleV_false`, `exec_stop_is_checked46`); stop bound without the pole constant (`stop_bound_exec46_nopole`, `stop_bound_execV_nopole`, section 5); `privacy_one_spend_final_np`, `_quick_np`, `_quick_eps_np`, `_eps_np`, and the V1 `privacy_one_spend_simulated_np`, `_two_witness_np`, `_two_witness_100_np` state the bound without `1/2^108`. Intermediate many-payments bounds still contain `n/2^108` (section 11.4); the many-payments headline bound itself `(q+k+n+p)/2^100` never contained it. |
| 3c. `hasAllSlotsPoleTrace` / `allSlotsCallExtra` / `R2LPAll*`; many-payments headline | **DONE for the headline proof** (`privacy_many_payments_quick_real_allSlots` no longer spends `n * allSlotsCallExtra`). `hasAllSlotsPoleTrace` is the constant `false` and `allSlotsCallExtra` still exists as a compatibility shim for four publication-fix modules and two redirect modules that still name them (§6). |
| 3d. `Kpole = 0`, `KpolePageOut = 0` | **PROVED** (§7). |
| Bounds not worse | **Yes, no bound got worse**; two bounds got smaller in their proofs (§4, §6, §7), none in its stated constant except `Kpole`/`KpolePageOut`. |

## 1. Method, and one thing the reader must know

The model change is: `PTOP.ComposeArithmetic23P.helper23` is **total** (`.ok (List.ofFn helperR)` at every `(lambda, chi)`). Everything else follows from that.

To keep the ~2,900-module closure of that definition compiling without rewriting ~110 statement copies, three predicates that expressed the old refusal were **retained as names with a tautological value** (`Legacy ∨ ¬Legacy`, with a lemma `*_true`), and the original definition was kept verbatim under a `*Legacy*` name:

| Name kept | Legacy form | Lemma |
|---|---|---|
| `ComposeArithmetic23P.helperClear23` | `helperClearLegacy23` | `helperClear23_true` |
| `ValidJoin44c.rowClear44` | `rowClearLegacy44` | `rowClear44_true` |
| `R2LRepairHelperModel.helperClearAllSlots23` | `helperClearAllSlotsLegacy23` | `helperClearAllSlots23_true` |

Consequence for reading any statement: a premise `helperClear23 … → X` is now a premise-free `X`; `poleTC45`, `poleV` are provably empty; `¬ poleTC45` guards in `validCov` are provably `True`. Where a proof needed the *content* of the old predicate (it extracted `chi ≠ value` from it) the proof was rewritten to use the muted copy residual and the total helper instead (§4.1). This is a definitional retirement, not a discharge by assumption: no new hypothesis, axiom or `sorry` was added.

## 2. Task 1 — Rust to `R0P.HvzkModel.totalHelper`, every `chi`

New module `proofs/prover-rust/attempt-bridge/R2LRepairHelperTotalModel.lean` (selection row added; imports `R2LRepairHelperMatch`, `CpAlignHelperC2`, `R0P.HelperTotal`). Statements (namespace `PTOP.R2L.Repair`):

1. `helperTermR_eq_totalSlotTerm (chi v w : F) : helperTermR chi v w = R0P.HvzkModel.totalSlotTerm chi v w` and `helperRowR_eq_totalHelperRow row chi : helperRowR row chi = R0P.HvzkModel.totalHelperRow row chi` — any field, no pole premise.
2. `helperR_physEquiv_eq_totalHelper pre index variant lam chi pub (hidx) (hvar) A (hA : ∀ c b, A c b = pre c (physEquiv b)) b : helperR pre index variant lam chi (physEquiv b) = R0P.HvzkModel.totalHelper pub lam chi A b` (active rows through `CpAlign.accumulated_eq_copyRowsAt`, inactive rows through `totalHelper_inactive_eq_zero`).
3. `helperAllSlots23_eq_totalHelper`: under `layout.phys = physEquiv`, `helperAllSlots23 … lam chi = .ok (List.ofFn fun k : Fin 1024 => rep.symm (totalHelper pub (rep lam) (rep chi) A k))`.
4. `s57HelperExact_eq_totalHelper` (payment-level): for a compiled payment with `CompileReturn32`, `CompilationStorage`, `layout.phys = physEquiv`, every `lam chi : Q4`: `s57HelperExact payment compiled lam chi = .ok (List.ofFn fun k => SRep.symm (totalHelper pub (SRep lam) (SRep chi) A k))`. No `chi`-off-pole premise.
5. `closure_1_call_once_ok`: for every canonical `lam chi`, `host_semantic.build_with_material.closure_1…call_once (compiled, publicOf32 payment compiled) (lam, chi) = ok (.Ok hv)` and `build_pool_v1_pair_forest_copy_helper_v1 … lam chi = ok (.Ok hv)` for the same `hv`.

The loop / row / term parts are the Step 2 results already in the tree: `copy_logup_helper_term_readback` (term, `0⁻¹ = 0`), `copy_logup_helper_row_readback` / `copy_row_residual_zero` (row), `build_copy_logup_helper_rows` (loop invariant), `build_copy_logup_helper_total` (totality), `copy_helper_v1_rows` (`regP − regC`). Items 4–5 compose them with the new item 1–3.

Axioms: items 1–3 and `helperClear23_true` use only `propext, Classical.choice, Quot.sound`. Items 4–5 additionally list the already adopted Rust library rows (`alloc.collections.TryReserveError`, `alloc.vec.Vec.try_reserve_exact`, `core.slice.Slice.chunks`, `core.slice.iter.Chunks`, `…Chunks…next`, `core.slice.iter.Iter…all`, `…any`) and **not** the `sort_unstable` / `dedup` rows. Output: `build/proofs/hvzk3-20261210/audit-out/Hvzk3AuditA.out`.

## 3. Task 2 — pole-free attempt bridge

- `R2LS57Stage6Helper.closure_1_call_once_total`: removed the four unused parameters `_sortTotal _sortAdopted _dedupTotal _dedupAdopted`; the error alternative `(e = ActivePole ∧ …) ∨ (e = Public ∧ …)` became `e = Public ∧ …`. **Strengthened** (fewer premises, fewer outcomes). Caller `R2LS57Stage6Exec` adapted (its `helperActivePole` case is gone; the constructor `Stage6ExecOutcome.helperActivePole` still exists in the outcome type and is now never produced).
- `R2LRepairHelperMatch.s57HelperExact_eq_helperAllSlots23`: same four parameters removed. **Strengthened.** Caller `R2LRepairJoinModel.helper_row_eq` adapted.
- `R2LRepairHelperModel`: `helperAllSlots23` was already total (Step 2). Retired: `clear_bad_card45_allSlots`, `added_bad_poles_card_allSlots`, `bad_Q_card45_allSlots`, `helper_pole46_allSlots`, `exec_pole_point46_allSlots`, `stop_bound_exec46_allSlots` (**unnecessary**: the event they bound is empty). `pole_mass45_allSlots` kept, proved by emptiness (`poleTC45AllSlots_false`). New: `helperAllSlots23_eq_helper23 : helperAllSlots23 … = helper23 …` (`rfl`).
- `CpAlignHelperC2.helperClearAllSlots23_iff_offPole`: retired (**became false** under the tautological `helperClearAllSlots23`, and unnecessary: there is no pole test to align). No other module used it.
- `helperClearAllSlots23_imp_helperClear23`: kept (trivial).

## 4. Task 3 — one-spend privacy

### 4.1 Proof repairs forced by the total helper (content of the old predicates)

| Declaration | Change | Classification |
|---|---|---|
| `ValidJoin43h.model_clear_row43` (active row is pole-clear) | deleted | **became false** at a pole with a nonzero-weight slot equal to `chi` |
| `ValidJoin43d1.model_helper_row_residual43` | premises `hp hc` removed; proved from `residual_zero_total43` | strengthened |
| `ValidJoin43j.model_helper_residual_zero43` | premise `clear` kept as unused name; body uses the total lemma | unchanged statement, new proof |
| `ValidJoin44c.genuine_helper_residual44` | `clear` kept as unused; proved from `genuine_helper_residual44_total` | unchanged statement, new proof |
| `ValidJoin49j.active_helper_readback49`, `49k.inactive_helper_readback49` | first conjunct `rowClear44_true` | unchanged statement |
| `ComposeArithmetic23P.helper23` | **model change**: total | definition |
| `ComposeArithmetic23P.semantic_helper_received23` | premise `clear` removed | strengthened (no caller) |
| `ComposeArithmetic27P.padded_helper27`, `ComposeCheckZeroHelperNative/Instance/Raw/Witness`, `SatEpsInstance.helper23_ok_clear`, `CoverSelectedPrefix`, `V1HelperReachability` | proof only (`if_pos clear` / `split` removed) | unchanged statements |
| `ComposeStop45P.clear_bad_card45` | proved by emptiness | unchanged statement |
| `ComposeStop46P.helper_pole46` | proof only | unchanged statement |

### 4.2 Headline statements, before / after

**`PTOP.AspisPrivacyCertificate62.privacy_one_spend_final`** (`OneSpendFinal.lean`)

- Before: premise `valid : ∀ pc, validCov … (CovPrefix37 …) (fun tc => ¬ poleTC45 … tc) (W42 …)`; premise `helper_balance_added : ∀ lambda chi, helperClear23 pre index variant lambda chi → ∑ r, helperR pre index variant lambda chi r = 0`; conclusion `|…| ≤ ((Q1/2^186 + (Q2+1256)/2^159 + 1/2^108 + 1/2^200) + 56/2^190)`.
- After: `validCov … (CovPrefix37 …) (fun _ => True) (W42 …)`; `helper_balance_added : ∀ lambda chi, ∑ r, helperR … = 0`; conclusion **identical**.
- Quantifier/carrier/failure-event changes: none. What changed is that the model refuses nowhere, so validity and the helper balance are required at every challenge; both are supplied for the real compiled payments by the total track (`witnessValidTotal_added`, `helper_balance_total`, `material_cube_total`, `AllPay.witnessTotal_at_store`, all from Step 2). The premises are not weaker than before as literal premises (they are stronger: they also cover poles); they are not stronger as obligations on the prover, because the earlier theorem charged the pole refusal to the `1/2^108` term and the prover no longer refuses.
- Bound: unchanged (`1/2^108` still present, see §5). Not worse.
- Axioms: `[propext, Classical.choice, Quot.sound]`.

**`PTOP.AspisPrivacyCertificate62.privacy_one_spend_final_quick`** (`QPCCorollary.lean`): the same two premise changes; conclusion identical; axioms `[propext, Classical.choice, Quot.sound]`.

### 4.3 What was not restated

`V1Close.privacy_one_spend_simulated`, `_two_witness`, `_two_witness_100` (`V1PrivacyHeadlines.lean`) have **unchanged statements**: bound `Q1/2^186 + (Q2+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsPole + 56/2^190` (and `2*((Q1+Q2+1)/2^100)` under `hPole : 8 * epsPole ≤ 1/2^109 + 1/2^137`). Their hypothesis structure `OriginalHypotheses` still has the fields `valid` (with the `¬ poleTC45` guard), `helper_balance_added` and `material_cube_clear_added` in clear-conditioned form. Those forms are now tautologically unconditional, so the theorems compile and their meaning is the pole-free one, but their text still shows the guards, and `epsPole` is still a free non-negative parameter (it can be instantiated at `0`). The same field shapes are constructed in `AllPayBridge`, `AllPayStore`, `AspisStoreUniform`, `CpAlignNoTerm` and consumed in ~15 V1/many-payment modules; changing them was not attempted. Axioms of the three theorems: `[propext, Classical.choice, Quot.sound]` (`Hvzk3AuditC.out`).

## 5. Pole events empty; stop bound without the pole constant

New leaf module `proofs/privacy/certificates/HvzkNoPole46.lean` (namespace `PTOP.HvzkNoPole46`; selection row added):

- `poleTC45_false`, `poleV_false`: `¬ poleTC45 …`, `¬ poleV …` (so the guard in every `validCov … (fun tc => ¬ poleTC45 …)` is `True`).
- `exec_stop_is_checked46`: for the instance helper, an executed stop of attempt `j` off `BadT38` satisfies `CheckedCut45`; the alternative `PoleCut45` (outcome `.refused .helperPole`) cannot occur (it would force `s.helper … = .error .activePole`, impossible for `helper23`; this is `exec_pole_point46` plus `poleTC45_false`).
- `stop_bound_exec46_nopole` and `stop_bound_execV_nopole`: `StopBoundExec46 … epsChk` and `StopBoundExecV … epsChk`, where `stop_bound_exec46` / `stop_bound_execV` gave `4096 * fibre45 / 2^256 + epsChk`. The pole constant is `(2^-112 .. 2^-112 + 2^-140)` per attempt, `8 *` it is about `2^-109`; with `epsChk` proved `0` for the real call (`checked_cut_mass_zero`), the stop slot `K * eps` of the game bound is zero.

These are additions, not edits: `compose_final52V_gen`, `compose_finalW`, `privacy_final55`/`62`, `total190_63` and the ~110 copies of the bound in the 62/63/V1/many-payment chain still carry `K * (pole + epsChk)` and the literal `1/2^108`. **The `1/2^108` term is therefore still in every stated one-spend bound.** The bound is valid and not worse; it is looser than the pole-free model needs by at most `2^-108`. Deriving the tight form means re-instantiating `approx_modelV` with the `_nopole` bound (one theorem per generation of `compose_final*`), then re-proving the numeric lemmas `slot_value55`, `privacy_numbers55`, `total190_distinct63`, `total190_63`, `wallet_numeric_charged67`, `ComposeCheckZeroNumeric`, `SatEpsBound`, and every statement copy.

## 6. Many-payments headline

`ManySpend.Quick.AllSlots.privacy_many_payments_quick_real_allSlots` (and `_core`):

- Statement: unchanged (`distributionDistance … ≤ ((q + k + n + p : Nat) : ℚ) / 2^100`).
- Proof before: real prover (`quickNativeCodeAllSlots`, `helperAllSlots23`) compared with the base model; per call a divergence event `PoleAt` of mass at most `allSlotsCallExtra B = B/2^186 + 1256/2^159 + 1/2^108 + 1/2^200 + 56/2^190` (`B = phase q k n p = q + 1111 k + 56846432 p + 28423216 n`); total `manyPaymentBound + n * allSlotsCallExtra B`, absorbed by `arithmetic_allSlots`.
- Proof after: `quickNativeCodeAllSlots_run_eq` (new, equality of the two single-call runs under the sufficiency premise) and `honestCallGuarded21_allSlots_eq`, `callCode21_allSlots_eq`, `attempt_allSlots_eq`, `semantic_allSlots_eq` (equalities, replacing the `…_eq_or_…` dichotomies) make the real observations of the two providers equal for every draw; the divergence term is zero, and the unrounded bound is `manyPaymentBound` alone, closed by the existing `ManySpend.CampOwn.arithmetic`. Unrounded bound: before `manyPaymentBound + n * allSlotsCallExtra B`, after `manyPaymentBound`. Stated bound unchanged. Not worse.
- Axioms (`Hvzk3AuditD.out`): `propext, Classical.choice, Quot.sound` plus the already adopted Rust library rows (`TryReserveError`, `try_reserve_exact`, `Vec.dedup`, `Slice.sort_unstable`, `Iterator.any.default`, `U16.count_ones`, `U16.trailing_zeros`, `Slice.chunks`, `Chunks`, `…next`, `Iter…all/any`). These rows were already used by this theorem's inputs; the added axiom-diff listing marks the theorem `new` only because the earlier audit set did not name it.
- Retired: `R2LPAllOneCall` (whole module, `oneCall_allSlots_pole_mass` and the `gmPole`/adaptive pole-mass chain) — **unnecessary**; `hasAllSlotsPoleTrace` is now the constant `false`; `quickNativeCodeAllSlots_run_eq_or_pole`, `honestCallGuarded21_allSlots_eq_or_poleTrace`, `inner_pole_average_le`, `PoleAt`, `one_call_poleAt_mass_le` are kept as **compatibility shims** with their old statements (each proved by emptiness / `Or.inl`), because `FixStorePrivacy`, `FixKeysPrivacyBridge`, `FixChainUnrounded` (publication fixes, still carrying `+ n * allSlotsCallExtra`) and `AspisRREmitDiverge`, `AspisRRPageHop` still name them. They are dead weight and should be removed together with those modules' pole branches in a follow-up. `allSlotsCallExtra` and `arithmetic_allSlots` remain for the same reason.

## 7. Redirect resistance

- `AspisRREmit.Kpole b := 0` (was `allSlotsCallExtra (phase b.work b.submissions b.calls 0)`); `Kpole_eq_zero`, `Kpole_nonneg`. `Kpole_eq` now states `Kpole b = 0` (before: the explicit positive formula `(work + 1111 submissions + 28423216 calls)/2^186 + 1256/2^159 + 1/2^108 + 1/2^200 + 56/2^190`, retired). `calls_mul_Kpole_le` (`b.calls * Kpole b ≤ (work+submissions+calls)/2^107`) now holds with left side `0`.
- `TablePoleAt`, `tablePoleAt_mass_le`, `tablePole_union_mass_le`: same statements (`≤ Kpole b`, `≤ b.calls * Kpole b`), now proved by emptiness (`tablePoleAt_false`). The private pole-mass machinery of `AspisRREmitPole` was deleted.
- `AspisRRPageOut.KpolePageOut b = Kpole (pageOutBudget b) = 0` (`KpolePageOut_eq : KpolePageOut b = 0`; before: the explicit positive formula at `28424742` reads per call). `calls_KpolePageOut_linear_bound` and the `hkpole` component of `AspisRRPageOut3Final7Num.walletTotalError7_zero_ws_le` re-proved for the value `0`.
- The composite constants of the page-out release headline (`(96/100) * calls / 2^100` and its components) are unchanged: the `hkpole` component keeps its allotment `(5/1000) * calls` as slack. The additive term `b.calls * Kpole b` that appears in the `redirect_resistance_emitted_*` bounds is now `0`.
- Axioms (`Hvzk3AuditE.out`): `Kpole_eq_zero`, `KpolePageOut_eq` `[propext, Quot.sound]`; the others `[propext, Classical.choice, Quot.sound]`.

## 8. Complete list of removed or changed theorems and their status

Became false (deleted): `ValidJoin43h.model_clear_row43`; `CpAlignHelperC2.helperClearAllSlots23_iff_offPole`.
Became unnecessary (deleted): `R2LRepairHelperModel.{clear_bad_card45_allSlots, added_bad_poles_card_allSlots, bad_Q_card45_allSlots, helper_pole46_allSlots, exec_pole_point46_allSlots, stop_bound_exec46_allSlots}`; `R2LPAllAttempt.{semantic_allSlots_eq_or_slots, attempt_allSlots_eq_or_slots, callCode21_allSlots_eq_or_reached_pole, poleTrace_glob38_imp_poleTC45}` (replaced by equality forms); the module `R2LPAllOneCall`; the private pole-mass lemmas of `AspisRREmitPole`.
Strengthened (statement): `closure_1_call_once_total`, `s57HelperExact_eq_helperAllSlots23`, `semantic_helper_received23`, `model_helper_row_residual43`, `Kpole_eq`, `KpolePageOut_eq`, the two one-spend headlines (premises now unconditional, conclusion identical).
Re-proved, same statement: see §4.1 and §6–7.
Weakened: **none.** The only statements whose assumptions are textually stronger than before are the two one-spend headlines' `valid` / `helper_balance_added` premises, for the reason in §4.2.
Added as tautologies (§1): `helperClear23`, `rowClear44`, `helperClearAllSlots23`.

## 9. Receipts

All Lean compiles ran on `BUILD_USER@BUILD_HOST` in their own `systemd-run --user --scope` with `MemoryHigh=6G MemoryMax=8G MemorySwapMax=0 TasksMax=256`, `lean -j1 -M7000 -DElab.async=false`, at most two at a time, disk floor 60 GiB, toolchain `Lean 4.36.0-rc2`. Walker: `build/proofs/hvzk3-20261210/scripts/walk3.py` (compiles a list of flat module names in dependency order from `OFFLOADS/hvzk3-20261210/src` into `objects/`, skips a module only if its source hash is unchanged and all its dependencies were skipped, blocks dependents of a failure). Staging and list generation were local helper scripts (`stage.py`, `mklist.py`: tar of the changed and downstream sources from this worktree, closure over `plan.json`); `coherence.py` checks that every `.olean` is newer than every `.olean` it imports.

- Final state: **2,932 modules** (the downstream closure of `ComposeArithmetic23P` and of every other changed module, plus `R2LRepairHelperTotalModel` and `HvzkNoPole46`) have an exit-0 receipt compiled against the final sources and final dependencies: `coherence.py` reports 2,932 modules, 0 missing, 0 incoherent pairs. Per-module receipts: `build/proofs/hvzk3-20261210/RECEIPTS.tsv` (module, tag, exit, wall, peak RSS, swaps, source sha256). Peak RSS of one compile: 7,147,304 KiB (`AspisRefusalGuard3CloseG36`, below the 8 GiB cap); swap 0 everywhere; summed wall of the final receipts about 9,600 s; lowest free disk 64.1 GiB.
- `grep sorryAx` over the final receipts: none. No `axiom`, `sorry` or `native_decide` was added.
- Failed compiles during the work (13, each fixed in source, none re-run with a larger cap): `R2LRepairHelperTotalModel` ×3 (missing `open`s; a rewrite motive), `ComposeArithmetic27P` (`split` on the now `if`-free helper), `ComposeArithmetic23P` (a def that did not mention its section variables), `ValidJoin43h`, `ValidJoin43j` (retired clearness lemma), `R2LRepairHelperModel` (old pole section), `R2LPAllAttempt`, `R2LPAllPoleSplit` (`listExpect` of zero), `AspisRREmitFinal` (`positivity` after `rw`), `FixKeysPrivacyBridge` ×2 (import of `PoleAt`), plus `QPCCorollary` and `HvzkNoPole46` in later passes (a statement copy; missing `synthInstance.maxSize`/opens).
- Axiom audit: the 32 sources of `build/proofs/pin-next-20261209/audits/src` plus seven Step 3 audit sources (`audit-src/Hvzk3Audit{A..G}.lean`) compiled against the overlay + cone root. 27 + 7 exit 0; the five that exit 1 (`CompanionAudit`, `ManyPaymentsAudit`, `RedirectAudit`, `SatAudit`, `SatStoreAudit`) fail with unknown identifiers exactly as in the committed `audits/AUDITS.tsv` (they name modules outside the release selection). `AXIOM-DIFF-HVZK3.tsv` (against the cone audit): **200 identical, 25 new, 0 changed, no `sorryAx`**; the only non-standard axioms in any listed output are the adopted Rust library rows and the extracted-Rust constants already in the earlier audit.
- Selection manifest `build/proofs/selection/SELECTION-PIN-NEXT.tsv`: 32 source hashes updated, `R2LPAllOneCall` row removed, rows added for `R2LRepairHelperTotalModel` and `HvzkNoPole46` (10,212 modules).

## 10. Not done (owed)

1. (Superseded by section 11.) The `1/2^108` literal in the one-spend and V1 headlines is removed by the `_np` theorems; the intermediate many-payments bounds (`manyPaymentBound`, `CampOwnArithmeticCore`) still carry `n/2^108`.
2. Restating `OriginalHypotheses` / `StatementHypotheses` / `ValidCovered44` without the guard text (§4.3). The `_np` theorems reuse these structures unchanged.
3. Removing the compatibility shims (§6) and the pole branches of `FixStorePrivacy`, `FixKeysPrivacyBridge`, `FixChainUnrounded`, `AspisRREmitDiverge`, `AspisRRPageHop`.
4. Stage 3.4 (completeness `RefusedPoleTest` / `OffPole` predicates of `AspisHonestConcreteFullCoreG32`, `…W17`): untouched.
5. Stage 3.5: one clean full replay of the 10,212-module selection, the full `make_pn_audit` axiom audit against `AXIOM-DIFF-20261208.tsv`, `cargo test --release` (no Rust file changed in Step 3), verifier SBF/LiteSVM gates, and the `PIN-RECORD.md` update.

## 11. Step 3b (`hvzk3b`): pole-free stated bounds

Source revision: branch `codex/hvzk-pin-20261209`, the commit that contains this section.  Build: `BUILD_USER@BUILD_HOST`, `OFFLOADS/hvzk3-20261210` overlay on the complete HVZK cone root, as in section 9.  No existing module was edited, so the 2,932-module receipt set of section 9 stays valid; Step 3b adds **52 new leaf modules** under `proofs/privacy/certificates/`, none imported by any existing module.

### 11.1 Method

`ComposeModelV.approx_modelV` takes one scalar `eps` for both the pole mass (`hpole`) and the executed-stop bound (`bound`).  Instantiated at `eps := epsChk`, `hpole` is discharged by `poleV_false` (the mass of an empty event is `0 <= epsChk`) and `bound` by `stop_bound_execV_nopole`.  This gives `compose_final52V_gen_nopole`, `compose_final52V_nopole`, `compose_finalV_nopole` (module `HvzkNoPoleFinal46`) and `compose_finalW_raw_gen_np`, `compose_finalW_np` (`HvzkNoPoleWq`, `HvzkNoPoleWr`) with the stop slot `K * epsChk` instead of `K * (4096 * fibre45 / 2^256 + epsChk)`.  The chain above them was then copied theorem by theorem into modules `HvzkNoPole_<name>`: each copy has the same hypotheses and proof as the original, the slot `K*(P + epsChk)` replaced by `K*epsChk` (the generic `privacy_game62` already took the slot as a parameter), the constants lemma `full_constants62` restated with `8*epsChk`, and `1/2^108` deleted from the arithmetic.  Names carry the suffix `_np`.  The generator was a local text transformation; every module was compiled and the compiled theorem is the one audited.  Nothing was assumed: no hypothesis, axiom, `sorry` or `native_decide` was added.

### 11.2 Headlines, before / after (exact bounds)

All hypotheses are those of the corresponding section 4 theorem (premise shapes unchanged; the `valid`, `helper_balance_added` forms of section 4.2).  Only the conclusion changed.

| Theorem (module) | Before | After |
|---|---|---|
| `privacy_one_spend_final` / `privacy_one_spend_final_np` (`OneSpendFinal` / `HvzkNoPole_OneSpendFinal`) | `Q1/2^186 + (Q2+1256)/2^159 + 1/2^108 + 1/2^200 + 56/2^190` | `Q1/2^186 + (Q2+1256)/2^159 + 1/2^200 + 56/2^190` |
| `privacy_one_spend_final_quick` / `_quick_np` (`QPCCorollary` / `HvzkNoPole_QPCCorollary`) | as above | as above, without `1/2^108` |
| `privacy_one_spend_final_eps` / `_eps_np` (`SatEpsFinal` / `HvzkNoPole_SatEpsFinal`) | `... + 1/2^108 + 1/2^200 + 8*epsChk + 56/2^190` | `... + 1/2^200 + 8*epsChk + 56/2^190` |
| `privacy_one_spend_final_quick_eps` / `_quick_eps_np` (`QPCClearCorollary` / `HvzkNoPole_QPCClearCorollary`) | `... + 1/2^108 + 1/2^200 + 8*epsPole + 56/2^190` | `... + 1/2^200 + 8*epsPole + 56/2^190` |
| `privacy_native_wallet69_charged` / `_np` (`..63_69mc`) | native wallet conclusion with `1/2^108 + 8*epsChk` | the same with `8*epsChk` |
| V1 `privacy_one_spend_simulated` / `_np` (`V1PrivacyHeadlines`) | `Q1/2^186 + (Q2+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsPole + 56/2^190` | without `1/2^108` |
| V1 `privacy_one_spend_two_witness` / `_np` | `2 * (the bound above)` | `2 * (the bound without 1/2^108)` |
| V1 `privacy_one_spend_two_witness_100` / `_np` (needs `8*epsPole <= 1/2^109 + 1/2^137`) | `2*((Q1+Q2+1)/2^100)` | `2*((Q1+Q2+1)/2^100)` (same stated bound; the premise-to-bound step now has `1/2^108` of slack) |

The old theorems remain in the tree with their old statements and are valid but looser; the superseded statements are not edited.  Their bound is the new bound plus `1/2^108`.

New arithmetic (`HvzkNoPoleNumeric`): `privacy_one_spend_nopole_100 (Q1 Q2 : Nat) : (Q1/2^186 + (Q2+1256)/2^159 + 1/2^200) + 56/2^190 <= (Q1+Q2+1)/2^100` and the `epsChk` form `privacy_one_spend_nopole_eps_100`.  This is the exact relation between the new stated bound and the `(Q1+Q2+1)/2^100` headline; it does not change what the one-spend game bound means (section 2 of the security contract is unchanged; no work metric or adversary changed).

What the new bounds do **not** do: the `epsChk`/`epsPole` slot stays a free non-negative parameter; the `_100` forms still need the premise on it.  The `Q1/2^186`, `(Q2+1256)/2^159`, `1/2^200`, `56/2^190` terms are untouched.

### 11.3 Axioms and receipts

`#print axioms` (`build/proofs/hvzk3-20261210/audit-out/Hvzk3bAudit.out`, source `audit-src/Hvzk3bAudit.lean`, exit 0): `compose_finalV_nopole`, `compose_finalW_np`, `privacy_native_wallet69_charged_np`, `privacy_one_spend_final_np`, `privacy_one_spend_final_quick_np`, `privacy_one_spend_final_quick_eps_np`, `privacy_one_spend_final_eps_np`, `privacy_one_spend_simulated_np`, `privacy_one_spend_two_witness_np`, `privacy_one_spend_two_witness_100_np`, `privacy_one_spend_nopole_100`, `privacy_one_spend_nopole_eps_100`: all `[propext, Classical.choice, Quot.sound]`.

Compile receipts for the 52 modules, one clean pass in dependency order (tag `hvzk3bfinal`, each in its own `systemd-run --user --scope`, `MemoryHigh=6G MemoryMax=8G MemorySwapMax=0`, `lean -j1 -M7000`, Lean 4.36.0-rc2, one at a time): `build/proofs/hvzk3-20261210/RECEIPTS-3b.tsv` (module, status, exit, wall s, peak RSS KiB, swaps, source sha256).  All exit 0, summed wall about 126 s, peak RSS 4,983,420 KiB, swap 0.  No existing module was recompiled for Step 3b because none changed; the full 10,212-module replay is still owed (section 10, item 5).  Failed compiles on the way, each fixed in source and not rerun with a larger cap: leaf-module scope name; a rewrite of the now-absent `256^32` in two numeric copies; three modules whose copies duplicated a declaration (structure) or imported both `OneSpendFinalEpsS5` and `SatEpsFinal` (two theorems of the same name), which were dropped as redundant; `two_witness_acceptance_100` not selected for copying at first.

### 11.4 Not done in Step 3b

1. Many-payments intermediate bounds: `ManyPaymentArithmetic`, `CampOwnArithmeticCore`, `CampMetricCore` and the `Multi*`/`MsFinal*`/`WireMulti*` chains state `n/2^108` in internal bounds, which are absorbed into the stated `(q+k+n+p)/2^100`.  No `_np` copy was made; they would need the same chain copy.  The many-payments headline bound is unchanged and does not mention `1/2^108`.
2. Compatibility shims of section 6 (`allSlotsCallExtra`, `hasAllSlotsPoleTrace`, `PoleAt`, `one_call_poleAt_mass_le`, `inner_pole_average_le`, `quickNativeCodeAllSlots_run_eq_or_pole`, `honestCallGuarded21_allSlots_eq_or_poleTrace`, `arithmetic_allSlots`) and their users `FixStorePrivacy`, `FixKeysPrivacyBridge`, `FixChainUnrounded`, `AspisRREmitDiverge`, `AspisRRPageHop` are **kept**: removing them edits existing modules and recompiles their downstream closure, which was not possible before the 08:30 replay.  The tautological predicates of section 1 are likewise kept.
3. `AdaptiveAspisStatement` / `V1OriginalHypotheses` (statement-only definitions that contain `1/2^108` and structures): not copied; they are definitions of targets, not used by the `_np` headlines.
4. Selection manifest: rows for the new modules are in `build/proofs/selection/SELECTION-PIN-NEXT.tsv`.
