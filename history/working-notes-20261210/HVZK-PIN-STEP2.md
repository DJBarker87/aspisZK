# HVZK Pin — Step 2 (`gm-hvzk2`)

- **Branch:** `codex/hvzk-pin-20261209` (pushed to `archive` only; `main` untouched)
- **Step 1 base:** `4d6efc77d80` (on `origin/main` `2e674fa393c` lineage; Rust = this branch, QUICK prover build, 32-bit wasm page, selection `build/proofs/selection/SELECTION-PIN-NEXT.tsv`)
- **Step 2 commits prior to this report:**
  - `eb15277a460` — commit fresh muted-copy `AspisX1.{Funs,Types}` and `ProverAspis.{Funs,Types}` emissions + `SHA256SUMS`
  - `15762bf2f90` — adopt `R0P.{CopyMuted,CopyDegMuted,LogUpChainMuted,HelperTotal}`, prove Obligation 1 (`VDeg 27`) and Obligation 2 (muted pole bad-event bound), fix `logup.rs` Aeneas `lift` collision, repair verifier/prover/privacy/completeness Lean cone
  - `e2463e06235` — fix 5 cone modules (`R2LPAllAttempt`, `R2LRepairJoinColumns`, `R2LRepairJoinSuffix`, `CpAlignModelSemHelpers`, `CpAlignModelSemA`)
- **Build host & workdir (prior to owner stop at 17:16 GMT):** `BUILD_USER@BUILD_HOST`, `OFFLOADS/hvzk2-20261209` (every job run in its own `systemd-run --user --scope` with `MemoryMax=8G`, `MemoryHigh=6G`, `MemorySwapMax=0`; `Swaps: 0` on every completed step)
- **Scope boundary:** This report records only what is proved and checked in Step 2. **No privacy or HVZK claim is made here for the Rust prover or for the end-to-end release privacy/redirect-resistance theorems** — Rust-to-model refinement of the muted lane and pole-term removal in privacy/redirect-resistance belong to **Step 3** (§5).

---

## 1. Emission, Rust Loop Fix, and Selection Update

### 1.1 Freshly Emitted Packages and Hashes
Tools: `OFFLOADS/emission-gate-20261206/fresh-tools-run/build/bin` via `build/proofs/emission/run_all.sh`.

During focused compilation of `ProverAspis.Funs`, the original `while row_index < rows.len()` loop in `build_copy_logup_helper_total` (`crates/aspis-statement/src/logup.rs`) triggered an Aeneas `lift` binding name collision in `build_copy_logup_helper_total_loop.body`. Changing that loop to `for row_index in 0..rows.len()` (`15762bf2f90`, 7 lines changed in `crates/aspis-statement/src/logup.rs`) eliminated the collision and re-emitted cleanly (`emit-fix`: exit `0`, wall `4:33.18`, peak RSS `2,475,592 KiB`, swap `0`).

| File | `main` (`2e674fa393c`) SHA-256 | Step 2 (`15762bf2f90`) SHA-256 | Notes |
|---|---|---|---|
| `proofs/extracted/relayer-base/verifier/src/AspisX1/Funs.lean` | `a29cb39935ac1d924d61aab55d402cee03851bb18dd975d4d6315f836d0bc14a` | `cd85f8284baf3a88ece093936449caabc8fde9c9efa743b03899f7b81593ec1c` | Muted `copy_residual` (`eb15277a460`) |
| `proofs/extracted/relayer-base/verifier/src/AspisX1/Types.lean` | `1ff833bfdc20c9c16d43a0c542e625ead3f1d16113b75699985d69f53339db10` | `33c67197d143499cab06d342a0c637e845c1714ad84cdf1c1656098e18866a7a` | 4 `Source:` line-comment shifts only |
| `build/proofs/frozen-pin/pin/packages/client-quick/src/ProverAspis/Types.lean` | `2763485d6cfbba6ea65ad3272c5e32157b71b8c8203e8b3e24a413afeab73841` | `949298b5247ae1001a6556d9cd0b81f025a03b2dc022fabad1639c8c1a366df9` | `LogUpError`/`LogUpSide`/`no_pole` closures removed |
| `build/proofs/frozen-pin/pin/packages/client-quick/src/ProverAspis/Funs.lean` | `7d045d7a5aa35fcf51939de3b154f706b53df2dd864d28d101181fc5052cfbef` | `4e780457d2e2d011f9db33c9c396470d8089a3cef16b250c57a7069db54880ca` | `eb15277a460` had `f1cf4a54…`; updated after `logup.rs` `while → for` fix |
| `proofs/extracted/pool-v2-notes/src/AspisX2/*` | unchanged | unchanged | 6/6 files byte-identical to `main` |

**Dead `no_pole` helpers in `crates/aspis-r1-cost-probe/src/host_semantic.rs`: KEPT.** Charon reachability already excludes `no_pole`, `row_clear`, `rows_clear`, `lean_copy_row_values`, and their helper functions from `ProverAspis.{Funs,Types}`, whereas deleting them would shift `Source:` line comments throughout `ProverAspis` and break the `prover full-check` pole-comparison unit tests.

### 1.2 Adopted Model Modules and Selection Manifest
Four model modules from `codex/hvzk-model-20261208` were adopted directly into `proofs/foundations/core/R0P/` and added to `build/proofs/selection/SELECTION-PIN-NEXT.tsv` (**10,207 → 10,211 modules**; `stage_unified.py` verified acyclic graph and all hashes/imports OK at `e2463e06235`):

- `proofs/foundations/core/R0P/CopyMuted.lean` — aliases `copyResidualMuted := copyResidual`, `copyFamilyMuted := copyFamily`; proves `copyResidualMuted_eq_zero_iff` (L38), `copy_evaluate_row_muted` (L50), `copy_holds_muted_iff` (L57), `copyDenomProd_ne_zero_of_off_pole` (L242), `copyDenomProd_eq_zero_imp_bad` (L256), `copy_holds_muted_iff_copy_holds_unmuted_of_off_pole` (L264).
- `proofs/foundations/core/R0P/CopyDegMuted.lean` — Obligation 1 degree theorems (see §2.1).
- `proofs/foundations/core/R0P/LogUpChainMuted.lean` — Obligation 2 muted pole bad-event and probability theorems (see §2.2).
- `proofs/foundations/core/R0P/HelperTotal.lean` — total honest helper `totalHelperRow` (L29), `totalHelper` (L36), unconditional zero-residual proofs `copyResidualMuted_totalHelperRow` (L88), `copyResidualMuted_totalHelper` (L121), `copyFamilyMuted_holds_traceWithTotalHelper` (L156), off-pole equality `totalHelper_eq_existingHonestHelper` (L290), and global/inactive sum-zero theorems `totalHelper_sum_eq_zero` (L440), `totalHelper_inactive_eq_zero` (L480), `totalHelper_inactive_sum_eq_zero` (L503).

---

## 2. What Is Proved (Obligations 1 & 2, Core Model, and Repaired Bridges)

### 2.1 Obligation 1 — Per-Variable Degree Bound `VDeg 27` for the Muted Terminal (**PROVED**)

In `proofs/foundations/core/R0P/Copy.lean`, the production `copyResidual` (L131) is updated to the muted formula:
```lean
def copyDenomProd (row : CopyRowExtension K) (chi : K) : K :=
  ((chi - row.producerValues 0) * (chi - row.producerValues 1)) *
    ((chi - row.consumerValues 0) * (chi - row.consumerValues 1))

def copyResidual (row : CopyRowExtension K) (helper chi : K) : K :=
  copyDenomProd row chi * copyResidualUnmuted row helper chi
```
where `copyResidualUnmuted` (L116) is the prior unmuted cross-multiplied LogUp residual.

Per-variable degree breakdown in every sumcheck variable `v_i` (`i : Fin 10`):
- Copy accumulator values and weights (`CopyDeg`): `≤ 2` (`SemDegFamilies.lean:439`).
- `copyDenomProd` (4 linear factors in values of degree `≤ 2`): `4 × 2 = 8` (`SemDegFamilies.lean:470`, `CopyDegMuted.lean:22`).
- `copyResidualUnmuted`: `≤ 9` (`SemDegFamilies.lean:482`).
- `copyResidual` (= `copyResidualMuted = copyDenomProd * copyResidualUnmuted`): `8 + 9 = 17` (was `9`; `SemDegFamilies.lean:500`, `CopyDegMuted.lean:27`).
- `copyEvaluateWithSelectors` (`active * copyResidual`, active selector has degree `1`): `1 + 17 = 18` (was `10`; `SemDegFamilies.lean:509`, `CopyDegMuted.lean:33`).
- `eqValue zc v * copyEvaluateWithSelectors`: `1 + 18 = 19 ≤ 27` (`CopyDegMuted.lean:40, 48`).
- Lane budget (`ldeg_copyFamily`, `vdeg_laneAt`): `18 ≤ 26` (unchanged; `SemDegFamilies.lean:520, 697`, `CopyDegMuted.lean:57, 68`).
- Full 29-lane muted terminal (`terminalValue`): `1 + 26 = 27` (unchanged; `SemVirtualDeg.lean:12`, `CopyDegMuted.lean:80`).

| File | Lines | Theorem | Before Statement | After Statement |
|---|---:|---|---|---|
| `proofs/foundations/relayer-updates/R0P/SemDegFamilies.lean` | L470 | `vdeg_copyDenomProd` | *(new)* | `VDeg 10 (fun _ => 8) (fun v => copyDenomProd (r v) chi)` |
| `proofs/foundations/relayer-updates/R0P/SemDegFamilies.lean` | L482 | `vdeg_copyResidualUnmuted` | *(extracted from old `vdeg_copyResidual`)* | `VDeg 10 (fun _ => 9) (fun v => copyResidualUnmuted (r v) (h v) chi)` |
| `proofs/foundations/relayer-updates/R0P/SemDegFamilies.lean` | L500 | `vdeg_copyResidual` | `VDeg 10 (fun _ => 9) (fun v => copyResidual ...)` *(unmuted)* | `VDeg 10 (fun _ => 17) (fun v => copyResidual ...)` *(muted)* |
| `proofs/foundations/relayer-updates/R0P/SemDegFamilies.lean` | L509 | `vdeg_copyEvaluate` | `VDeg 10 (fun _ => 10) (fun v => (copyEvaluateWithSelectors ...).1)` | `VDeg 10 (fun _ => 18) (fun v => (copyEvaluateWithSelectors ...).1)` |
| `proofs/foundations/relayer-updates/R0P/SemDegFamilies.lean` | L520 | `ldeg_copyFamily` | `LDeg (fun _ => 26) (fun v => copyFamily.residuals ...)` | **Identical** (`18 ≤ 26`, now for muted `copyFamily`) |
| `proofs/foundations/relayer-updates/R0P/SemDegFamilies.lean` | L697 | `vdeg_laneAt` | `VDeg 10 (fun _ => 26) (fun v => laneAt ... i)` | **Identical** (all 29 lanes, lane 28 muted) |
| `proofs/foundations/core/R0P/SemVirtualDeg.lean` | L12 | `vdeg_terminalValue` | `VDeg 10 (fun _ => 27) (fun v => terminalValue pub lam chi θ μ zc B (honestClaims t v) v)` | **Identical** (source unchanged; proved for muted `terminalValue`) |
| `proofs/foundations/core/R0P/SemVirtualDeg.lean` | L30, L42 | `vdeg_virtualPoly`, `virtualDeg` | `VDeg 10 (fun _ => 27) (virtualPoly ...)`, `VirtualDeg pub B t` | **Identical** (discharges `IndDeg 27` for `R0P.SemBadSets`) |
| `proofs/foundations/core/R0P/CopyDegMuted.lean` | L22, L27, L33, L40 | `vdeg_copyDenomProd` (`≤ 8`), `vdeg_copyResidualMuted` (`≤ 17`), `vdeg_copyEvaluateMuted` (`≤ 18`), `vdeg_eq_copyEvaluateMuted` (`≤ 19`) | *(new)* | Standalone muted copy degree chain |
| `proofs/foundations/core/R0P/CopyDegMuted.lean` | L48 | **`vdeg_eq_copyEvaluateMuted_le_27`** | *(new)* | `VDeg 10 (fun _ => 27) (fun v => eqValue zc v * (copyEvaluateWithSelectorsMuted ...).1)` |
| `proofs/foundations/core/R0P/CopyDegMuted.lean` | L57, L68, L80 | `ldeg_copyFamilyMuted` (`≤ 26`), `vdeg_laneAtMuted` (`≤ 26`), `vdeg_terminalValueMuted` (`≤ 27`) | *(new)* | Standalone muted lane & terminal wrappers |

Prover-side polynomial degree lemmas were updated consistently (`I3CopyPolynomial.lean:16` `copyResidualFormula_degree` `9 → 17`, `I3CopyAttachment.lean:43` `copyResidualPolynomial_degree` `9 → 17`, `I3CopyOraclePolynomial.lean:16` `copyOraclePolynomial_degree` `10 → 18`; still `≤ 26` in `I3AssembledDegree.lean`).

---

### 2.2 Obligation 2 — Muted Pole Bad-Event Bound and Soundness Probability Term (**PROVED**)

All Obligation 2 theorems are proved from scratch in `proofs/foundations/core/R0P/LogUpChainMuted.lean` (lines 135–463) directly from the muted copy formula, without reusing the unmuted pole predicate.

#### Step-by-step derivation (formalized in Lean)
1. **Definition of the muted pole bad event (`LogUpChainMuted.lean:135`):**
   ```lean
   def mutedPoleBad (pub : Public K) (t : Trace K) (lam chi : K) : Prop :=
     ∃ b : Fin 1024, CopyActiveRow b ∧ copyDenomProd (copyRowsAt pub lam t b) chi = 0
   ```
   This is the exact event where muting turns the copy check on at least one active row into `0 = 0`.
2. **Equivalence off `mutedPoleBad` (`copy_holds_iff_unmuted_of_not_mutedPoleBad`, L139):**
   If `¬ mutedPoleBad pub t lam chi`, then `copyDenomProd ≠ 0` on every active row, so `CHolds copyFamily pub lam chi t ↔ CHolds copyFamilyUnmuted pub lam chi t`.
3. **Exact set characterization (`mutedPoleBad_iff_zero_or_poleSet`, L218):**
   - `poleSet_mem_imp_mutedPoleBad` (L153): every link endpoint value in `poleSet t lam` sits in an active row slot, so `chi ∈ poleSet t lam → mutedPoleBad`.
   - `mutedPoleBad_zero` (L204): active row `11` has an empty consumer slot `1` (value `0`), so `chi = 0` always satisfies `mutedPoleBad`.
   - `mutedPoleBad_imp_zero_or_poleSet` (L188): any active-row slot value is either `0` (empty slot) or a link endpoint value in `poleSet t lam`.
   - Therefore `mutedPoleBad pub t lam chi ↔ chi = 0 ∨ chi ∈ poleSet t lam`.
4. **Per-candidate cardinality counts:**
   - **`mutedPoleBad_card_le_273` (`LogUpChainMuted.lean:228`):** Since `copyLinks.length = 136`, `(poleSet t lam).card ≤ 2 × 136 = 272`, so:
     $$|\{\chi \in K \mid \mathrm{mutedPoleBad}(\mathrm{pub}, t, \lambda, \chi)\}| \le |\{0\}| + |\mathrm{poleSet}(t, \lambda)| \le 1 + 272 = \mathbf{273}.$$
   - **`mutedChiRoundBad_card_le_544` (`LogUpChainMuted.lean:269`):** Combining `mutedPoleBad` (`≤ 273`) with roots of the nonzero partial-fraction numerator `numer (valueSet pub t lam) (signedCount pub t lam)` (degree `≤ |valueSet| - 1 ≤ 271`) gives:
     $$|\{\chi \in K \mid \mathrm{mutedChiRoundBad}(\mathrm{pub}, t, \lambda, \chi)\}| \le 273 + 271 = \mathbf{544},$$
     matching `R0P.SemSource.semRoundBudget 1 = 544` (`proofs/foundations/core/R0P/SemRounds.lean:796`).
   - Direct muted LogUp soundness (`logup_step_of_not_mutedChiRoundBad`, L309): off `mutedChiRoundBad` and `lambdaRoundBad`, `CHolds copyFamily` and the two helper sums imply `CopyLinkBalance pub t`.
5. **Conversion from pole count to soundness probability under `semChal`:**
   - Extension field size: `P = 2^31 - 1 = 2,147,483,647`, `|WideExact| = P^4 = (2^31 - 1)^4 = 21,267,647,892,944,572,736,998,860,269,687,930,881`.
   - Sampler rejection-bias slack (`R0C.ModuloCounting.deltaQ`): `deltaQ = 1 / 2^120`.
   - Per-element `semChal` atom (`semChal_event`):
     $$\mathrm{atom} = \frac{1 + \delta_Q}{P^4} = \frac{1 + 2^{-120}}{(2^{31} - 1)^4} \approx 4.701977 \times 10^{-38} \approx 5.960464 \times 10^{-8} \cdot 2^{-100}.$$
   - In round 1 (`χ`-round), `R0P.SemD2Glue` takes a union bound over at most `100` committed candidate traces (`candidates_card ≤ 100`), giving at most `100 × 273 = 27,300` pole values for `χ` (`mutedPoleBad_round1_semChal_mass`, L353):
     $$\Pr_{s}\!\left[\exists t \in \mathrm{candidates},\; \mathrm{mutedPoleBad}(\mathrm{pub}, t, \lambda, \mathrm{semChal}(s))\right] \le 27{,}300 \cdot \frac{1 + 2^{-120}}{(2^{31}-1)^4} \approx 1.283640 \times 10^{-33}.$$
   - Multiplying by $2^{100}$:
     $$27{,}300 \cdot \frac{1 + 2^{-120}}{(2^{31}-1)^4} \cdot 2^{100} = 0.0016272068\ldots \in [0.0016272,\; 0.0016273].$$
   - Across the 25 semantic verifier-charge rows (`25 × 27,300 = 682,500`), the pole share is:
     $$25 \cdot 27{,}300 \cdot \frac{1 + 2^{-120}}{(2^{31}-1)^4} \cdot 2^{100} = 0.0406801701\ldots \in [0.04068,\; 0.04069].$$

#### Comparison with the Old Unmuted Pole Term
In the old unmuted soundness proof (`proofs/foundations/core/R0P/SemRounds.lean:210–213, 420–455`), `chiRoundBad` already excluded `chi = 0 ∨ chi ∈ poleSet t lam` (with `|{0}| + |poleSet| ≤ 1 + 272 = 273` per candidate, `100 × 273 = 27,300` across 100 candidates, and `100 × 544 = 54,400` for the full `χ`-round budget in `R0P.SemD2Glue`).

| Quantity | Old Unmuted Pole Term | New Muted Pole Term | Exact Multiple of `2^-100` | Lean Proof (`LogUpChainMuted.lean`) |
|---|---|---|---|---|
| Per-candidate pole count | `1 + 272 = 273` (`SemRounds.lean:427–455`) | **`273`** (`mutedPoleBad`) | — | `mutedPoleBad_card_le_273` (L228) |
| Single-candidate pole mass | `273 · (1 + δ_Q) / P^4` | **`273 · (1 + δ_Q) / P^4`** | `0.0000162721 · 2^-100` (`≤ 0.0000163 · 2^-100`) | `mutedPoleBad_semChal_mass` (L332), `mutedPoleBad_single_le_two_neg_100` (L426) |
| **Round-1 pole mass (≤ 100 candidates)** | **`100 · (1 + 272) · (1 + δ_Q) / P^4`** | **`27,300 · (1 + δ_Q) / P^4`** (**exact equality**) | **`0.0016272068 · 2^-100`** (`∈ [0.0016272, 0.0016273] · 2^-100`) | `mutedPoleBad_round1_semChal_mass` (L353), `mutedPoleBad_round1_ge/le_two_neg_100` (L432, L438), `mutedPoleBad_round1_eq_old_pole_bound` (L445) |
| Full `χ`-round mass (pole `273` + num roots `271`, 100 cand.) | `54,400 · (1 + δ_Q) / P^4` (`semRoundBudget 1 = 544`) | **`54,400 · (1 + δ_Q) / P^4`** (**identical**) | `0.0032424927 · 2^-100` (`≤ 0.003243 · 2^-100`) | `mutedChiRoundBad_card_le_544` (L269), `mutedChiRoundBad_round1_semChal_mass` (L390), `mutedChiRoundBad_round1_le_two_neg_100` (L451) |
| 25-row semantic verifier-charge pole share | `25 · 27,300 · (1 + δ_Q) / P^4` | **`25 · 27,300 · (1 + δ_Q) / P^4`** (**identical**) | **`0.0406801701 · 2^-100`** (`∈ [0.04068, 0.04069] · 2^-100`) | `mutedPoleBad_25rows_bracket_two_neg_100` (L457) |

**Result:** The pole bad-event term in the soundness bound **does not worsen** — it is **bit-for-bit identical** to the old unmuted pole term (`27,300 · (1 + 2^-120) / (2^31 - 1)^4 ∈ [0.0016272, 0.0016273] · 2^-100` per round-1 challenge, `∈ [0.04068, 0.04069] · 2^-100` across the 25 semantic verifier-charge rows).

---

### 2.3 Repaired Verifier, Prover, Privacy, and Completeness Bridges (and Assumptions)

- **Verifier seeds (2):**
  - `proofs/soundness/verifier-and-pool/refine/AspisSemBCopyResidual.lean` — `SemBFact_copy_residual` updated to match the two extra `QM31.mul` calls (`producer_denominator * consumer_denominator` and `q24 * unmuted`) and refine `AspisX1...copy_residual` to muted `R0P.copyResidual` with **unchanged theorem signature**.
  - `proofs/soundness/verifier-and-pool/refine/AspisSemBEvaluateNative.lean` — **zero source edits needed**; compiles directly against updated `AspisSemBCopyResidual`.
  - Supporting verifier refine modules: `AspisHonestCopyZero.lean` (shortened `copy_holds` using `copyDenomProd = 0` at `χ = 0`), `AspisSemanticCopyTransport.lean` (unfold `copyDenomProd`/`copyResidualUnmuted` in `map_copyResidual`).
- **Prover seeds (30 + `CompilerRowPole35c`):**
  - Updated `CompilerRowCopyHelper{22,Loop22,V1_22}`, `CompilerRowCopyAlgebra22`, `CompilerRowCopySummand{25,26}`, `CompilerRowCopyPole25`, `CompilerRowPole35c`, `CompilerRowPadActive26j`, `CompilerRowWire27e`, `I3Copy{Polynomial,Attachment,OraclePolynomial,Readback}`, `CpVerifTermCopy`, `Pin3ConMaskCopyTotal` to the muted residual and total helper `build_copy_logup_helper_total`.
  - Updated `R2LS57Stage6Helper`, `R2LS57Stage6Sum`, `R2LRepairHelperModel`, `R2LRepairHelperMatch`, `R2LJoinNoPoleCounterexample` to the total, pole-free `build_with_material.closure_1`.
- **Privacy Cluster 1 (witness-totalization without weakening headlines):**
  - Added `witnessValidTotal_added` / `AllPayModel.witnessTotal_of_model` / `AllPay.witnessTotal_at_store` across `ValidJoin43c`, `ValidJoin44{c,d}`, `ValidJoin49{ac,ad,af,at,av,j,l}`, `R2LMaterial{Boundary,Cube,Helper}`, `R2LAllPayments`, `AllPayBridge`, `AllPayStore`, `SatEpsInstance`, and wired it into `Fix31LiveNoTerm`, `Fix31LivePerCall`, `Fix32LivePerCall`, `CpAlignNoTermAbstract`, and `CpAlignNoTerm`.
  - Headline privacy theorems (`Fix31LivePerCall.oneCall_live_step_general`, `Fix32LivePerCall.oneCall_live_step_general`, `CpAlignNoTerm.attemptCode21_ne_terminal_arithmetic`, `R2LPAllCampaign.privacy_many_payments_quick_real_allSlots`) retained **unchanged statements**.
- **Completeness Cluster 2 (total helper W1–W11 & `CpAlign*`):**
  - Made `AspisHonestHelperColumnW8.helperTerm` total (`some ((chi - val)⁻¹ * wt)`), added unconditional `*_total` lemmas across `AspisHonestWideW1X`, `AspisHonestWideTransportW1X`, `AspisHonestMaskedWideW4`, `AspisHonestSemanticEndpointW4`, `AspisHonestIdentifyW6`, `AspisHonestCopyHelper`, `AspisHonestHelperColumnW8`, `AspisHonestComposeW9`, `AspisHonestComposeW11`, `AspisHonestMaskReads`.
  - Dropped the now-unnecessary `OffPole` premise from `CpAlignZeroPadAccept.explicit_accept_ks23_zeroPad` and the `offPole` field from `ModelSemPrefix` (`CpAlignModelSemA`), `ModelSemAligned` (`CpAlignModelSem`), and `ModelOpenAligned` (`CpAlignModelOpen`); set `CpLinkPole.realPole := ∅` (`mem_realPole_iff : chi ∈ realPole c lam ↔ False`).
- **5 cone-fix modules (`e2463e06235`):**
  - `R2LPAllAttempt.lean` (L87: removed obsolete `if_pos hclear` on total `helperAllSlots23`),
  - `R2LRepairJoinColumns.lean` & `R2LRepairJoinSuffix.lean` (added `attribute [local irreducible] PTOP.R2L.Repair.helperAllSlots23` + `congrArg qm31ToQ4`),
  - `CpAlignModelSemHelpers.lean` (removed obsolete `split_ifs` on total `helperAllSlots23`),
  - `CpAlignModelSemA.lean` (replaced inline `semanticFrom3` inversion on concrete `PR c`/`WR c` with polymorphic `semanticFrom3_success_inv` to avoid kernel reduction blow-up / `memory_exception`).
- **Assumptions retained / added:**
  - **Zero new axioms, zero `sorry`s, zero added hypotheses assuming conclusions.**
  - All existing adopted Rust library axioms (`Platform64`, `StdVecTryReserveExact*`, `StdSortUnstableU16*`, etc.) remain unchanged; `R2LRepairHelperMatch.s57HelperExact_eq_helperAllSlots23` and `R2LS57Stage6Helper.closure_1_call_once_total` no longer even use the `sort`/`dedup` assumptions (kept as unused `_` parameters for downstream caller compatibility).

---

## 3. Complete Audit of Retired, Deleted, and Changed-Signature Declarations

Across `4d6efc77d80..e2463e06235` (`84 files changed, 3,950 insertions(+), 4,911 deletions(-)`, including `3,730 insertions(+), 3,708 deletions(-)` in non-emitted files), **42 Lean declarations were removed** across 7 files, and **36 Lean declarations/structures had signature changes**. Every single one is accounted for below. **Zero theorems were weakened.**

### 3.1 All 42 Removed Declarations (Retired / Deleted)

#### A. Became False Under Muting / Total Helper (6 declarations)

| File (old line) | Declaration | Classification | Before Statement | After Status / Replacement |
|---|---|---|---|---|
| `proofs/completeness/real-prover-link/CpAlignHelperC2.lean:340` | `not_refusedPoleTest_of_helperAllSlots23` | **Became false** | `helperAllSlots23 ... = .ok hv → ¬ RefusedPoleTest (g32T x w hwh) lam chi` | **Retired.** `helperAllSlots23` is now total and returns `.ok` at every `(lam, chi)`, including poles. No longer needed because `explicit_accept_ks23_zeroPad` dropped `OffPole`. |
| `proofs/prover-rust/attempt-bridge/R2LRepairHelperModel.lean:183` | `helperAllSlots23_ok_imp_helper23_ok` | **Became false** | `helperAllSlots23 ... lam chi = .ok hv → helper23 ... lam chi = .ok hv` | **Retired.** `helperAllSlots23` returns `.ok` at poles where legacy `helper23` returns `.error .activePole`. |
| `proofs/prover-rust/trace-and-checks/lean/CompilerRowPole35c.lean:26` | `residual_at_producer_pole` | **Became false** | `chi = pv0 → pw0 ≠ 0 → chi - pv1 ≠ 0 → chi - cv0 ≠ 0 → chi - cv1 ≠ 0 → residual ... h ≠ 0` | **Retired & replaced** by `residual_zero_at_pole` (`CompilerRowPole35c.lean:36`): `(chi = pv0 ∨ chi = pv1 ∨ chi = cv0 ∨ chi = cv1) → residual ... h = 0`. |
| `proofs/prover-rust/trace-and-checks/lean/CompilerRowPole35c.lean:49` | `pole_counterexample_zmod7` | **Became false** | `∀ h : ZMod 7, residual (2 : ZMod 7) 2 3 4 5 1 0 0 0 h ≠ 0` | **Retired.** Over muted `residual`, every `h : ZMod 7` gives `0` (instance of `residual_zero_at_pole`). |
| `proofs/prover-rust/trace-and-checks/lean/CompilerRowCopyPole25.lean:16` | `rows_pole25` | **Became false** | `build_pool_v1_pair_forest_copy_helper_v1 ... = ok (.Ok helper) → ∀ i < 1024, (weighted producer/consumer slots ≠ chi)` | **Retired.** `build_pool_v1_pair_forest_copy_helper_v1` now calls `build_copy_logup_helper_total` and returns `ok (.Ok helper)` even at poles. |
| `proofs/prover-rust/attempt-bridge/R2LJoinNoPoleCounterexample.lean:353` | `build_with_material_closure1_active_pole_at_zero` | **Became false** | `build_with_material.closure_1 ... (lam, 0) = ok (.Err r1_wire.Error.ActivePole)` | **Retired.** `build_with_material.closure_1` no longer calls `no_pole` and never returns `Error.ActivePole` (see `closure_1_call_once_total` in `R2LS57Stage6Helper.lean:468`). |

#### B. Became False / Obsolete — Removed Emitted `no_pole` / `row_clear` / `rows_clear` / `lean_copy_row_values` Chain (32 declarations)

| File (old line) | Declaration(s) | Classification | Before Statement (Summary) | After Status |
|---|---|---|---|---|
| `proofs/prover-rust/attempt-bridge/R2LJoinNoPoleCounterexample.lean:396` | `helper23_disagrees_with_emitted_no_pole_at_zero` | **Became false / obsolete** | `helper23 ... = .ok ... ∧ build_with_material.closure_1 ... = ok (.Err ActivePole)` | **Retired.** Emitted `no_pole` is gone and `closure_1` returns `.Ok` unconditionally. *(Pure-model lemma `earlyGuard_unfixed_disagrees` retained in file.)* |
| `proofs/prover-rust/attempt-bridge/R2LJoinNoPoleCounterexample.lean:199, 247, 263` | `row_clear_spec`, `row_clear_false_of_slot_eq`, `rows_clear_false_of_active_slot_eq` | **Became unnecessary / obsolete** | Functional specs of removed emitted `host_semantic.{row_clear,rows_clear}` returning `ok false` on slot collision | **Deleted** (target emitted functions removed from `ProverAspis.Funs`). |
| `proofs/prover-rust/attempt-bridge/R2LJoinNoPoleCounterexample.lean:45, 54, 61, 66, 71, 76, 85, 95, 101, 104, 111, 123, 133` | 13 private helpers: `RowSides`, `spec_to_ok`, `arr_idx_ok`, `slice_idx_ok`, `usize_wrapping_add_1`, `u32_wrapping_add_1`, `u32_and_15_eq`, `usize_wrapping_shr_4_val`, `qm31Beq`, `qm31Beq_eq_true_iff`, `qm31_eq_beq`, `qm31_ne_beq`, `row_clear_inner_spec` | **Became unnecessary** | Private WP/arithmetic/loop lemmas used exclusively to prove `row_clear_spec` / `rows_clear_false_of_active_slot_eq` | **Deleted** along with the retired `row_clear` theorems. |
| `proofs/prover-rust/attempt-bridge/R2LRepairHelperMatch.lean:505, 565, 626, 696, 1158, 1288` | `host_limb_value_of_tuple_limb_value`, `host_tuple_limbs_of_limb_vals`, `host_tuple_limbs_eq_tuple_value`, `lean_copy_row_values_exact`, `rows_clear_spec`, `host_semantic_no_pole_iff_helperClearAllSlots23` | **Became unnecessary / obsolete** | Refinement chain matching removed emitted `host_semantic.{limb_value,tuple_limbs,lean_copy_row_values,rows_clear,no_pole}` against `helperClearAllSlots23` | **Deleted** (~1,190 lines removed). Emitted `host_semantic.no_pole` chain no longer exists in `ProverAspis.Funs`; `s57HelperExact_eq_helperAllSlots23` now proves direct unconditional agreement. |
| `proofs/prover-rust/stage-5-7/R2LS57Stage6Helper.lean:36, 67, 95, 148, 234, 269, 381, 426, 475` | `bank_cell_total_any`, `limb_value_total_any`, `tuple_limbs_total_any`, `add_copy_endpoint_total_any`, `add_copy_link_total_any`, `lean_copy_row_values_total_any`, `row_clear_total_any`, `rows_clear_total_any`, `host_semantic_no_pole_total` | **Became unnecessary / obsolete** | Totality proofs for the removed emitted `host_semantic.no_pole` call chain | **Deleted** (~640 lines removed). Target emitted functions no longer exist in `ProverAspis.Funs`. |

#### C. Became Unnecessary / Replaced by Unconditional Total Theorems (4 declarations)

| File (old line) | Declaration | Classification | Before Statement | Replacement (Strengthened) |
|---|---|---|---|---|
| `proofs/prover-rust/attempt-bridge/R2LRepairHelperMatch.lean:1455` | `copy_logup_helper_term_ok_of_ne` (private) | **Replaced / strengthened** | `absQM31 chi ≠ absQM31 endpoint → copy_logup_helper_term ... = ok (.Ok q) ∧ ...` | Replaced by `copy_logup_helper_term_total_ok` (unconditional, no `chi ≠ endpoint` premise). |
| `proofs/prover-rust/attempt-bridge/R2LRepairHelperMatch.lean:1854` | `copy_logup_helper_row_ok_of_clear` (private) | **Replaced / strengthened** | `(∀ j < 2, weighted slots ≠ chi) → copy_logup_helper_row ... = ok (.Ok q) ∧ ...` | Replaced by `copy_logup_helper_row_total_ok` (unconditional, no clear-slot premise). |
| `proofs/prover-rust/stage-5-7/R2LS57Stage6Helper.lean:752` | `copy_logup_helper_term_total` (private) | **Replaced / strengthened** | `∃ r, copy_logup_helper_term ... = ok r ∧ (r = .Ok _ ∨ r = .Err _)` | Replaced by `copy_logup_helper_term_total_ok` (`∃ q, copy_logup_helper_term_total ... = ok q`, no `Err` branch). |
| `proofs/prover-rust/stage-5-7/R2LS57Stage6Helper.lean:771` | `copy_logup_helper_row_total` (private) | **Replaced / strengthened** | `∃ r, copy_logup_helper_row ... = ok r ∧ (r = .Ok _ ∨ r = .Err _)` | Replaced by `copy_logup_helper_row_total_ok` (`∃ q, copy_logup_helper_row_total ... = ok q`, no `Err` branch). |

### 3.2 Changed-Signature Declarations and Structures (36 total — Zero Weakenings)

| File (old → new line) | Declaration(s) | Classification | Before → After |
|---|---|---|---|
| `proofs/completeness/real-prover-link/CpAlignZeroPadAccept.lean:197` | `explicit_accept_ks23_zeroPad` | **Strengthened** | Dropped `HonestCopyHelper.OffPole lam chi ...` hypothesis. |
| `proofs/completeness/real-prover-link/CpAlignModelSemA.lean`, `CpAlignModelSem.lean`, `CpAlignModelOpen.lean` | `ModelSemPrefix`, `ModelSemAligned`, `ModelOpenAligned` | **Updated (pole field removed)** | Dropped `offPole : HonestCopyHelper.OffPole ...` field (no longer needed by `explicit_accept_ks23_zeroPad`). |
| `proofs/completeness/real-prover-link/CpLinkPole.lean:55, 74→63` | `realPole`, `mem_realPole_iff` | **Strengthened** | `realPole := ∅`; `chi ∈ realPole c lam ↔ False` (was `↔ ¬ helperClearAllSlots23 ...`). |
| `proofs/completeness/model/AspisHonestHelperColumnW8.lean:337→358, 344→362, 351→366` | `addStep_eq`, `subStep_eq`, `helperRow_eq` | **Strengthened** | `Good chi s` premises made unused (`_hs`, `_hp`, `_hc`); `helperTerm` is total; unconditional `*_total` siblings added. |
| `proofs/prover-rust/stage-5-7/R2LS57Stage6Helper.lean:1062→419, 1115→468` | `build_copy_logup_helper_total`, `closure_1_call_once_total` | **Strengthened** | Conclusion strengthened from `∃ r, ... = ok r ∧ (r = .Ok _ ∨ r = .Err ActivePole)` to unconditional `∃ hv, ... = ok (.Ok hv)` (and `closure_1_call_once_total` dropped use of `sort`/`dedup` hypotheses). |
| `proofs/prover-rust/attempt-bridge/R2LRepairHelperMatch.lean:2104→914` | `s57HelperExact_eq_helperAllSlots23` | **Strengthened** | Dropped `sort`/`dedup` usage (kept `_`-prefixed for call-site stability); matches total `helperAllSlots23` unconditionally on `.ok`. |
| `proofs/prover-rust/trace-and-checks/lean/CompilerRowCopyHelper{22,Loop22,V1_22}.lean` | `copy_logup_helper_term_readback`, `hStep`, `copy_logup_helper_row_eq`, `hStep_spec`, `copy_logup_helper_row_readback`, `copy_row_residual_zero`, `HelperPost`, `HelperStepPost`, `helper_body_step`, `build_copy_logup_helper_rows`, `copy_helper_v1_unfold` (11 decls) | **Strengthened / updated to total builder** | Switched from partial `build_copy_logup_helper` / `copy_logup_helper_{row,term}` (with `LogUpError`/`LogUpSide` and pole-free side conditions) to total `*_total` builders (return `QM31` / `Vec QM31` directly, zero residual holds even at poles). |
| `proofs/foundations/core/R0P/Copy.lean:551→582, 565→607, 576→629` | `copy_row_fold`, `copy_evaluate_row`, `copy_residual_eq_zero_iff` | **Semantic update (muted formula) + exposed public** | Made non-`private` for `CopyMuted`/`LogUpChainMuted`; `copy_residual_eq_zero_iff` updated to `copyDenomProd row chi = 0 ∨ unmuted = 0`. |
| `proofs/foundations/relayer-updates/R0P/SemDegFamilies.lean:469→500, 486→509` | `vdeg_copyResidual`, `vdeg_copyEvaluate` | **Semantic update (muted degree)** | `9 → 17` and `10 → 18` (`ldeg_copyFamily ≤ 26` and `vdeg_terminalValue ≤ 27` unchanged). |
| `proofs/prover-rust/trace-and-checks/lean/I3Copy{Polynomial,Attachment,OraclePolynomial}.lean` | `copyResidualFormula_degree`, `copyResidualPolynomial_degree`, `copyOraclePolynomial_degree` | **Semantic update (muted degree)** | `9 → 17`, `9 → 17`, `10 → 18` (`I3AssembledDegree ≤ 26` unchanged). |
| `proofs/privacy/one-payment-relayer/lean/TraceReads{,P}.lean:75, 78` | `copy_helper_difference` | **Semantic update (muted formula)** | Difference coefficient updated from `Pden * Cden` to `(copyDenomProd)^2 = (Pden * Cden)^2`. |
| `proofs/completeness/real-prover-link/CpAlignNoTermAbstract.lean:36`, `proofs/privacy/real-prover/store-and-randomness/Fix31LiveNoTerm.lean:205, 264`, `Fix31LivePerCall.lean:134` | `rowQuickInputAllSlots_ne_terminal_arithmetic`, `attemptCode21_allSlots_ne_checked`, `attemptCode21_allSlots_ne_terminal`, `attemptCode21_rowOf_ne_terminal` | **Internal witness plumbing update** | Replaced `WitnessValid` / `witnessValidClear_added` parameter with `witnessValidTotal_added` (discharged internally via `AllPay.witnessTotal_at_store`; external headlines unchanged). |

---

## 4. Gate Receipts and What Remains Unverified

### 4.1 Completed Build-Host Receipts (Prior to Owner Stop at 17:16 GMT)
All executed on `BUILD_USER@BUILD_HOST` (`OFFLOADS/hvzk2-20261209`), each in its own `systemd-run --user --scope` with `MemoryMax=8G`, `MemoryHigh=6G`, `MemorySwapMax=0`, `Swaps: 0`:

| Job | Revision | Target / Scope | Exit | Wall | Peak RSS | Swap | Outcome |
|---|---|---|---:|---:|---:|---:|---|
| Re-emission (`emit-fix`) | `15762bf2f90` | `build/proofs/emission/run_all.sh` after `logup.rs` `while → for` | 0 | `4:33.18` | `2,475,592 KiB` (`2.36 GiB`) | 0 | Clean `ProverAspis.Funs` (`4e780457…`) |
| Focused Lean compiles (`focus`) | `15762bf2f90` | All 8 `R0P` modules (incl. `SemVirtualDeg`, `CopyDegMuted`, `LogUpChainMuted`, `HelperTotal`), all 4 emitted modules, all 10 verifier/honest-copy modules, all 30 prover seeds + `CompilerRowPole35c`, all 21 Cluster-1 modules, all 10 Cluster-2 W1–W11 modules | 0 | per-file | `≤ 5.78 GiB` | 0 | All focused targets compiled clean (note: `AllPayStore` initially OOM'd at `8.62 GiB` before making `AllPayModel.witnessTotal_of_model` polymorphic in `m`, after which `AllPayStore` compiled in `2.06 s`, `5.09 GiB`) |
| Incremental cone replay — Passes 1–2 (`cone`) | `15762bf2f90` | 76 seeds → 8,475/10,211 cone against 1,736 read-only `pin3` baseline objects (`OFFLOADS/pnland-ed79a5b0bb9/stage/objects`), `MAX_WORKERS=5` | nonzero | `7,743.2 s` (pass end) | `≤ 6.79 GiB` | 0 | Mid-run snapshot at `7,948 / 8,475` and pass-2 end at `8,366 / 8,475` showed **2 failures** (`R2LPAllAttempt`, `R2LRepairJoinColumns`) and **107 blocked** |
| Incremental cone replay — Passes 3–6 (`cone`) | `e2463e06235` | Resumed on top of prior `15762bf2f90` cone objects + read-only `pin3` baseline after fixing the 2 failures + 3 newly unblocked failures (`R2LRepairJoinSuffix`, `CpAlignModelSemHelpers`, `CpAlignModelSemA`) | 0 | `33,035.4 s` cumulative worker wall | `7,115,164 KiB` (`6.79 GiB`, `AspisRefusalGuard3CloseG36`) | 0 | Incremental resume finished `8,475 / 8,475` (`0` failed, `0` blocked) at `17:08:08Z`; `cone-SUMMARY.txt` & `cone-RECEIPTS.tsv` archived before cone `.olean` dir was removed |
| Full empty-dir replay (`hvzk2full`) | `e2463e06235` | `10,211` modules (`stage_unified.py` validated acyclic + all hashes/imports OK) | **STOPPED** | stopped at `17:16 GMT` | — | — | **Intentionally stopped by owner at 17:16 GMT** to keep the build host quiet; **DEFERRED until after Step 3** |

### 4.2 Explicitly Unverified / Deferred Items (Do Not Overclaim)
1. **No clean standalone cone rebuild after `e2463e06235`:** Before the 5 fixes in `e2463e06235`, the cone run on `15762bf2f90` hit 2 failures and 107 blocked modules (at `7,948 / 8,475` mid-run and `8,366 / 8,475` at pass end). Although incremental resume passes on top of the `15762bf2f90` cone cache ran to `8,475 / 8,475` after committing `e2463e06235`, the cone `.olean` directory was then deleted and **neither the 5 fixed modules (`R2LPAllAttempt`, `R2LRepairJoinColumns`, `R2LRepairJoinSuffix`, `CpAlignModelSemHelpers`, `CpAlignModelSemA`) nor their dependents have been rebuilt from scratch in a clean directory**.
2. **Full clean empty-directory replay of all 10,211 modules (`SELECTION-PIN-NEXT.tsv`):** **DEFERRED** until after Step 3 (stopped on purpose at `17:16 GMT`).
3. **Headline `#print axioms` release audit (`make_pn_audit.py` / `axdiff.py` vs `build/proofs/pin-next-20261209/audits/AXIOM-DIFF-20261208.tsv`):** **UNCHECKED** (depends on a completed clean replay object tree; deferred until after Step 3). Individual `#print axioms` lines in focused modules (`CopyDegMuted`, `LogUpChainMuted`, `SemVirtualDeg`, `HelperTotal`, `AspisSemBCopyResidual`, etc.) showed only `[propext, Classical.choice, Quot.sound]` (plus existing adopted Rust library rows where applicable) and zero `sorryAx`.
4. **Rust `--release` test suite (`cargo test --release -p aspis-prover --test r10_semantic_cut` and workspace tests) after the `crates/aspis-statement/src/logup.rs` `while → for` edit in `15762bf2f90` and the `r10_semantic_cut.rs` degree-18 edit in `4d6efc77d80`:** **DEFERRED** (no cargo build/test run tonight per owner instruction).

---

## 5. Step 3 Plan — Rust-to-Model Refinement of the Muted Lane & Privacy/Redirect Pole Removal

Step 2 established soundness (`VDeg 27` + identical muted pole bound) and kept the existing Lean proof stack compiling against the freshly emitted muted-copy verifier and total-helper prover. However, **the privacy and redirect-resistance headlines still carry the legacy pole-refusal model (`helper23`, `PoleCut45`, `1/2^108`, `hasAllSlotsPoleTrace`, `Kpole`, `KpolePageOut`)**, and the emitted total helper is not yet bridged directly to `R0P.HvzkModel.totalHelper`. Step 3 closes those remaining gaps in five ordered stages:

### Stage 3.1 — Direct Rust-to-Model Refinement of the Total Muted Helper
Bridge the emitted `ProverAspis.aspis_statement.logup.build_copy_logup_helper_total` directly to `R0P.HvzkModel.totalHelper` (`proofs/foundations/core/R0P/HelperTotal.lean`), eliminating any gap between the prover's Rust helper and the `R0P` muted model:
- `proofs/prover-rust/trace-and-checks/lean/CompilerRowCopyHelper22.lean` — add refinement lemma equating `copy_logup_helper_row_total` readback to `R0P.HvzkModel.totalHelperRow` for **all** `chi` (including poles where `0⁻¹ = 0`).
- `proofs/prover-rust/trace-and-checks/lean/CompilerRowCopyHelperLoop22.lean` & `CompilerRowCopyHelperV1_22.lean` — lift row equality to `build_copy_logup_helper_total` / `build_pool_v1_pair_forest_copy_helper_v1` = `R0P.HvzkModel.totalHelper` on all 1,024 rows unconditionally.
- `proofs/prover-rust/attempt-bridge/R2LRepairHelperModel.lean`, `R2LRepairHelperMatch.lean`, `proofs/prover-rust/stage-5-7/R2LS57Stage6Helper.lean` — drop the unused `_sortTotal`/`_sortAdopted`/`_dedupTotal`/`_dedupAdopted` parameters from `s57HelperExact_eq_helperAllSlots23` and `closure_1_call_once_total`; prove `helperAllSlots23` agrees with `R0P.HvzkModel.totalHelper` and never returns `.error .activePole`; retire `helperClearAllSlots23` and the remaining file `R2LJoinNoPoleCounterexample.lean` once no callers remain.

### Stage 3.2 — Retire Legacy Pole-Refusal Model & Remove `1/2^108` Pole Term in Privacy
Replace the partial `helper23` (which still branches on `helperClear23`) with the total helper in the privacy model, so privacy headlines reflect the pole-free muted prover:
- `proofs/privacy/one-payment-relayer/lean/ComposeArithmetic23P.lean` — switch `helper23` (L576) from `if helperClear23 lambda chi then .ok ... else .error .activePole` to unconditional `.ok` (retiring `helperClear23` L569), and update `semantic_helper_received23` (L1016) and `row14_helper_blind23` (L816) accordingly.
- `proofs/prover-rust/trace-and-checks/lean/ValidJoin44a.lean` — drop the `¬ poleTC45` guard inside `ValidCovered44` (the helper is valid at every `chi` under the muted copy equation).
- `proofs/privacy/certificates/ComposeStop45P.lean` & `ComposeStop46P.lean` — prove `PoleCut45 j x ↔ False` (`ComposeStop45P.lean:384`), retire `exec_pole_point46` / `helper_pole46` / `pole_exact46` (`ComposeStop46P.lean:303, 345, 588`), and update `stop_final46` (`ComposeStop46P.lean:691`) so the pole-stop mass term is `0`.
- `proofs/privacy/one-payment-relayer/lean/OneSpendFinal.lean` — update `privacy_one_spend_final` (L65) and `helper_balance_added` (L101) to drop the `1/2^108` pole term.
- `proofs/privacy/real-payment-check/v1lean/V1PrivacyHeadlines.lean` — update `privacy_one_spend_simulated` (L69), `privacy_one_spend_two_witness` (L86), and `privacy_one_spend_two_witness_100` (L102) with zero pole term (`epsPole = 0`).
- `proofs/privacy/real-prover/all-slots/{R2LPAllAttempt,R2LPAllDiverge,R2LPAllOneCall,R2LPAllPoleSplit,R2LPAllArith,R2LPAllCampaign,R2LPAllSatFinal}.lean` — eliminate `hasAllSlotsPoleTrace` (`R2LPAllAttempt.lean:44`), simplify `semantic_allSlots_eq_or_slots` / `attempt_allSlots_eq_or_slots` / `callCode21_allSlots_eq_or_reached_pole` / `honestCallGuarded21_allSlots_eq_or_poleTrace` (`R2LPAllAttempt.lean:57, 209, 345, 427`) and `quickNativeCodeAllSlots_run_eq_or_pole` (`R2LPAllDiverge.lean:79`) to exact equality without a pole branch, drop `PoleAt` / `poleTree` / `allSlotsCallExtra` (`R2LPAllOneCall.lean`, `R2LPAllPoleSplit.lean`, `R2LPAllArith.lean:16`), and re-prove `privacy_many_payments_quick_real_allSlots` (`R2LPAllCampaign.lean:288`) and `privacy_two_exhibited_payments_quick_real_allSlots` (`R2LPAllSatFinal.lean:38`) with zero pole overhead.

### Stage 3.3 — Zero Out Pole Terms in Redirect-Resistance (`Kpole = 0`, `KpolePageOut = 0`)
- `proofs/redirect-resistance/page-function/AspisRREmitPole.lean` — prove `TablePoleAt` (L78) is uninhabited for the total muted prover and set/prove `Kpole b = 0` (L44).
- `proofs/redirect-resistance/page-function/AspisRREmitFinal.lean` — update `Kpole_eq` (L61) and `calls_mul_Kpole_le` (L73) to `0`.
- `proofs/redirect-resistance/page-function/AspisRRPageOutCore.lean` & `AspisRRPageOut3ContractShape.lean` — prove `KpolePageOut b = 0` (`AspisRRPageOutCore.lean:541–544`) and simplify `calls_KpolePageOut_linear_bound` (`AspisRRPageOut3ContractShape.lean:273`) and downstream `AspisRRPageOut3{Call,Final,Final7,Final7Num}.lean` bounds.

### Stage 3.4 — Optional Completeness Pole-Predicate Cleanup (G32 / W17)
- `proofs/completeness/model/AspisHonestConcreteFullCoreG32.lean` (`RefusedPoleTest` L128, `attemptRefusedFullGen` L417), `AspisHonestConcreteFullCompleteG32.lean` (`attemptRefusedFull_iff` L133), `AspisHonestConcretePrefixW17.lean` (`attemptRefusedW17` L416), `AspisHonestExplicitAcceptW17.lean` (`explicit_accept_ks23` L479) — drop `RefusedPoleTest` / `OffPole` from the model-level attempt-refusal predicate so the G32/W17 honest-prover retry analysis reflects zero pole retries.

### Stage 3.5 — Final Post-Step-3 Release Verification (Deferred From Step 2)
Once Stages 3.1–3.4 are green on focused modules:
1. Run `cargo test --release -p aspis-prover --test r10_semantic_cut` and the `--release` workspace test suite once (confirming only the 11 pre-existing `main` failures and 0 new failures after the `logup.rs` and `r10_semantic_cut.rs` edits).
2. Re-run `build/proofs/emission/run_all.sh` only if any Rust file changes in Step 3 (otherwise verify zero emission drift against `15762bf2f90`).
3. Run verifier SBF CU + LiteSVM adversarial/fidelity gates against the new muted verifier binary (`aspis_r1_cost_probe_program.so`, SHA-256 `47b183cd…` from Step 1).
4. Run **one** clean empty-directory replay of the entire `SELECTION-PIN-NEXT.tsv` manifest (`replay_walk_pin3.py`, `--env single`, `MemoryMax=8G`, `MemoryHigh=6G`, `MemorySwapMax=0`) on `BUILD_USER@BUILD_HOST`.
5. Run the full headline `#print axioms` audit (`make_pn_audit.py` / `run_release_audit.sh` / `axdiff.py`) against `build/proofs/pin-next-20261209/audits/AXIOM-DIFF-20261208.tsv`, recording exact target, exit status, wall time, peak RSS, swap, revision, and axiom diff for every gate, and update `PIN-RECORD.md` for landing.

---

## 6. Cone root (`hvzk-cone`, 9-10 December 2026)

This closes item 1 of section 4.2: the 8,475-module cone, including the 5 modules fixed in `e2463e06235` and the 107 modules that had been blocked behind them, has now been built in one pass into a reusable objects root. It is not the full replay of the 10,211-module selection (item 2 of 4.2 remains deferred).

- **Source revision:** sources staged at `e2463e06235`; the worktree head `12b7a6a9520` differs from it only by this report (`git diff --stat e2463e06235 HEAD` shows `HVZK-PIN-STEP2.md` only). Plan sha256 per module checked by the walker before each compile.
- **Root:** `BUILD_USER@BUILD_HOST:OFFLOADS/hvzk2-20261209/cone-root/objects` (format pin3, sealed `chmod -R a-w`, 6.1 GiB). It holds the 8,475 freshly built cone objects plus hard links to the 1,736 unchanged non-cone objects of `OFFLOADS/pnland-ed79a5b0bb9/stage/objects`. The pin3 files were hard-linked only for non-cone modules, so no pin3 object was opened for writing. A layered `LEAN_PATH` (cone objects first, pin3 second) does not work: Lean resolves the first path entry that contains the top-level package directory (`AspisX1/`, `R0P/`), so the unchanged modules had to be linked into the root.
- **Path file for other jobs:** `OFFLOADS/hvzk2-20261209/cone-root/paths.txt` (one colon-separated line: the root, the Aeneas direct objects, the Lake package libraries). Prepend its content to `LEAN_PATH`; do not combine it with another pin's objects.
- **Walker:** `OFFLOADS/cone-repin-20261206/scripts/replay_walk_pin3.py`, unmodified, on a plan restricted to the cone (dependencies filtered to cone modules); `MAX_WORKERS=4`, each compile in its own `systemd-run --user --scope` with `MemoryHigh=6G MemoryMax=8G MemorySwapMax=0 TasksMax=256`, `-j1 -M7000 -DElab.async=false`, disk floor 60 GiB.
- **Result:** exit 0, wall 2:31:33 (summed worker wall 29,411.9 s), peak RSS of one compile 7,136,368 KiB (`AspisRefusalGuard3CloseG36`, below the 8 GiB cap), swap 0, lowest free disk 66.2 GiB.
  **total 8,475 | done 8,475 | failed 0 | blocked 0.** No source changed during this job; no module was rerun.
- **Receipts:** `build/proofs/hvzk-cone-20261209/RECEIPTS.tsv` (per module: lane, status, exit, wall, peak RSS, swap, source sha256), `SUMMARY.txt`, `ENVIRONMENT.txt`, `BREAKAGE.tsv` (empty).
- **Axiom audit:** the 32 audit sources of `build/proofs/pin-next-20261209/audits/src` were compiled against the cone root (3 at a time, same caps; max RSS 6,308,984 KiB, summed wall 72.97 s, swap 0). 27 exit 0. Five (`CompanionAudit`, `ManyPaymentsAudit`, `RedirectAudit`, `SatAudit`, `SatStoreAudit`) exit 1 exactly as in the committed `audits/AUDITS.tsv`: they name theorems whose modules are outside the release selection (unknown identifiers). All 200 theorems that print an axiom set have the same set as `audits/out` (`axdiff.py`: `{'identical': 200}`, no `sorryAx`; the sets contain only `propext`, `Classical.choice`, `Quot.sound` and the already adopted Rust-library rows). Outputs: `build/proofs/hvzk-cone-20261209/audit-out/`, diff: `AXIOM-DIFF-HVZK-CONE.tsv`. This compares the muted-copy cone against the 8 December pin-next outputs, which is the right comparison for "no new axiom from the HVZK change"; the committed `AXIOM-DIFF-20261208.tsv` is the older pin-versus-pin-next diff and is not changed. The audit was run against the cone root, not a full empty-directory replay, so item 3 of 4.2 is narrowed to "not repeated on the final full replay".
