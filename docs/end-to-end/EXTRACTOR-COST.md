# Extractor Cost Analysis & Proof Plan (`M-F1-7` Scoping)

> **Scope**: Phase A scoping deliverable for end-to-end item **M-F1-7** (`utxo_conservation_from_poseidon2_cr`), targeting the **HVZK pin** (`codex/hvzk-pin-20261209`, commit `e2463e06235`).  
> **Policy**: No new axiom is introduced. This document audits what the concrete spend-witness extractor computes, defines an exact cost measure in Poseidon2 permutation queries (and SHA-256 oracle queries), distinguishes the ideal-permutation query model from the standard-model arithmetic/bit-op work metric, derives the bound required for the M-F1-7 reduction, and gives a concrete staged plan to formalize it.

---

## 1. Why an Extractor Cost Bound Is Mandatory for `M-F1-7`

In `utxo_conservation_dichotomy` (`proofs/end-to-end/E2EUtxoConservation.lean`), any committed ledger sequence `events` satisfying the upstream invariants from M-F1-3 (extracted `SpendRelationCore` witnesses), M-F1-5 (distinct nullifiers), and M-F1-6 (authentic checkpoint anchors and leaf provenance) either:
1. obeys exact UTXO conservation (`totalWithdrawn + totalFees + unspentValue = totalDeposited`), or
2. exhibits a concrete **Poseidon2 break** (`SeqPoseidon2Break events extW` → `GlobalPoseidon2Break`): a collision in `nodeCompress`, `noteCommitment`, or `ownerKey`, or a zero-preimage of `noteCommitment`.

To conclude that case (2) occurs with negligible probability under the adopted **Poseidon2 collision/zero-preimage resistance assumption** (`Poseidon2FullCRBound`, matching M-F1-6's `Poseidon2CRBound`), we construct a reduction adversary `B` that:
1. runs the unaided adversary `A` against the Pool + verifier (issuing `Q_H` SHA-256 ROM queries, `Q_P` Poseidon2 queries, and `k` committed Pool transactions);
2. executes the on-chain Pool logic (emitting at most `81 · k` `nodeCompress` evaluations across `k` transactions); and
3. invokes the concrete witness extractor `E` once on each accepted terminal spend (`≤ k` invocations) to obtain `extW` and read off the explicit colliding pair or zero-preimage witness.

**Without a cost bound on `E`, Poseidon2 collision resistance is false**: `nodeCompress : M31^16 → M31^8` is compressing (domain size `(2^31 - 1)^16` vs codomain size `(2^31 - 1)^8 ≈ 2^248`), so collisions exist unconditionally by pigeonhole and are found with probability `≈ 1` once total queries reach `2^124`. Thus `Poseidon2FullCRBound(Q_P_tot)` is vacuous unless `Q_P_tot` (and, in the standard computational model, total runtime `T_B`) is explicitly bounded as a function of `(Q_P, Q_H, k)`.

---

## 2. What the Concrete Extractor Computes (Stage-by-Stage Audit)

The concrete spend-witness extractor in `proofs/foundations/core` runs a fixed 4-stage pipeline on a recorded accepted verifier run (`run : RunView`) and fresh extractor randomness (`coins : RawCoins`):

| Stage | Module & Entry Point | Exact Computation | Poseidon2 Permutations | New SHA-256 Oracle Queries |
|---|---|---|---|---|
| **1. Cut-word recovery** | `RawRecordedPublicSpendExtractorCore.lean:15` → `RawCutWordsFromRunExecutable.lean:49` (`extractFromRun`; binary variant `*Bin.lean:54`) | Deterministic pass over the recorded verifier oracle transcript (`RunView`) to parse the 29 initial codewords `W : Fin 29 → InitialWord K` and 5 final codewords `V : Fin 5 → FinalWord K`. | **0** | **0** |
| **2. Concrete byte-level GS/RR decoder bank** | `GSByteJointSpendExtractor.lean:27` → `GSConcreteByteDecoderBank.lean:14-47` (`run` / `sampleAndRun`) → `GSFixedInputDecoderFamily.lean:33` (`run`) | Maps `RawCoins := ActualWidePairInputTape 21377328` via `actualWidePairSamplerTape 21377328` into `((1025·112 + 256·112)·149) = 21,377,328` field pairs in `WideExact²` (`GSDecoderTapeReindex.lean:52`; rejection mass `≤ 2^-467`, `M31PairedSamplerRejectBound.lean:152`). Runs **29 initial** Guruswami–Sudan + Roth–Ruckenstein calls (`N = 2^20`, `deg = 1025`, `ℓ = 112`, `t = 149`) and **5 final** calls (`N = 2^18`, `deg = 256`, `ℓ = 112`, `t = 149`) using `GSConcreteInterpolation` and `RRFixedTapeRecovery.recover`. | **0** | **0** |
| **3. Joint candidate-list assembly** | `GSRuntimeInitialJointKeepCore.lean:21-79` → `GSConcreteInitialRuntimeJointCandidates.lean:26` (`jointCandidates_length_le_100`) | Intersects/prunes decoded codeword lists against runtime consistency constraints over `WideExact` / `M31Exact`, returning a concrete list `candidates` of length **`≤ 100`**. | **0** | **0** |
| **4. Candidate witness check** | `LiteralComputedCandidateExtract.lean:25-42` → `CandidateListWitnessExtract.lean:22-41` (`scanCount_le_100`) → `R1ListWitnessExtract` → `R1TraceWitnessExtract` → `proofs/foundations/relayer-updates/SpendRelation.lean:60-71` (`checkM31`) | Linearly scans `candidates` (at most **100** candidates, proved by `CandidateListWitnessExtract.scanCount_le_100` and `LiteralComputedCandidateExtract.scanCount_le_100`), reconstructs the candidate `Wspend` witness from the 29-column trace, and evaluates `SpendRelation.checkM31 pub w`. Returns the first candidate passing `checkM31`. | **≤ 80 per candidate** (literal) / **≤ 57** (CSE) → **≤ 8,000 per spend** (literal) / **≤ 5,700** (CSE) | **0** |

**Key structural observation**: Stages 1, 2, and 3 are **100% Poseidon2-free and SHA-256-free** (pure transcript parsing + algebraic interpolation/root-finding over `WideExact` = `QM31²` / `M31Exact`). Every Poseidon2 permutation evaluated by the extractor occurs inside Stage 4 (`SpendRelation.checkM31`).

---

## 3. Exact Cost Measure in Poseidon2 Permutation Queries

We define the **Poseidon2 query cost** `Q_P(C)` of any computation `C` as the exact number of calls to the width-16 Poseidon2 permutation `R0P.poseidonPermutation : (Fin 16 → M31Exact) → (Fin 16 → M31Exact)` (`R0P/Poseidon.lean:75`).

### 3.1 Primitive Permutation Counts (`R0P/Semantics.lean:24-71`)

| Primitive | Sponge / Compression Structure | Exact `poseidonPermutation` Calls |
|---|---|---|
| `ownerKey(sk)` | 1 absorb (`sk`) | **1** |
| `nullifierHash(sk, salt)` | 2 absorbs (`sk`, `salt`) | **2** |
| `noteCommitment(pk, val, asset, salt)` | 3 absorbs (`pk`, `val‖asset‖salt[0..5]`, `salt[6..7]‖0⁶`) | **3** |
| `nodeCompress(left, right)` | 1 permutation (`left ‖ right[0..6] ‖ (right[7] - c_dom)`) | **1** |
| `merkleRoot(leaf, path)` (depth 24) | 24 calls to `nodeCompress` | **24** |

### 3.2 Exact Per-Candidate Audit of `SpendRelation.checkM31`

Auditing `SpendRelation.check` (`proofs/foundations/relayer-updates/SpendRelation.lean:60-71`), `R1InputWitnessCheck.check` (`proofs/foundations/core/R1InputWitnessCheck.lean:56`), and `R1AppendPath.pathPrefix` (`proofs/foundations/core/R1AppendPath.lean:31`):

| Sub-check in `SpendRelation.checkM31` | Literal Calls | With CSE | Breakdown |
|---|---:|---:|---|
| `InputWitnessCheck.check` — commitment check | 4 | 4 | `ownerKey` (1) + `noteCommitment` (3) |
| `InputWitnessCheck.check` — Merkle membership input | 4 | 0 | Literal code re-evaluates `noteCommitment (ownerKey sk) ...` (4); CSE reuses it (0) |
| `InputWitnessCheck.check` — `nullifierHash` | 2 | 2 | `nullifierHash` (2) |
| `InputWitnessCheck.check` — `merkleRoot` (depth 24) | 24 | 24 | 24 × `nodeCompress` (24) |
| `changeCommitment` | 3 | 3 | `noteCommitment` (3) |
| `variantOutputCheck` | 3 (PT) / 0 (W) | 3 (PT) / 0 (W) | `noteCommitment` (3) for `PrivateTransfer`, 0 for `Withdrawal` |
| `appendCheck` — `outputPair` | 1 | 1 | `nodeCompress` (1) |
| `appendCheck` — `pathPrefix ... 20` | 20 | 20 | 20 × `nodeCompress` (20) |
| `appendCheck` — `pathPrefix ... carry` (`carry ≤ 19`) | ≤ 19 | 0 | Literal recomputes prefix up to `carry ≤ 19`; CSE reuses intermediate nodes from `pathPrefix ... 20` |
| **Total per candidate `w`** | **≤ 80** | **≤ 57** | Worst case: `PrivateTransfer` with `carry = 19` |

### 3.3 Per-Spend and `k`-Transaction Campaign Totals

- **Per accepted spend** (using the already-proved bound `scanCount_le_100 ≤ 100` from `CandidateListWitnessExtract.lean:41` / `LiteralComputedCandidateExtract.lean:38`):
  $$Q_{P,\mathrm{ext}}^{(1)} \le 100 \times 80 = 8{,}000 \text{ permutations (literal)} \qquad (\le 5{,}700 \text{ with CSE}).$$
- **On-chain Pool program** (consistent with M-F1-6 / `aspis/f3-hostsbf-20261114`):
  each committed Pool transaction performs at most `81` `nodeCompress` calls (`Q_{P,\mathrm{pool}}^{(1)} ≤ 81`).
- **Total Poseidon2 queries by reduction `B = (A, Pool, E)` over a `k`-tx sequence**:
  $$Q_{P,\mathrm{tot}} \le Q_P + (8{,}000 + 81)\,k = Q_P + 8{,}081\,k.$$
- **Total SHA-256 ROM queries by reduction `B`**:
  $$Q_{H,\mathrm{tot}} = Q_H \quad (\text{the extractor makes } 0 \text{ new SHA-256 oracle queries}).$$

---

## 4. Adversary Model & Work Metric Distinction (Per `AGENTS.md` §2)

We explicitly separate the two cryptographic models so there is **no silent change of metric or adversary**:

1. **Ideal-Permutation / Poseidon2-Oracle Model** (the exact query-bounded model used by M-F1-6's `Poseidon2CRBound` and by `Poseidon2FullCRBound` in `E2EUtxoConservation.lean`):
   - **Adversary**: unaided adversary `A` (no honest-user transcripts/oracles; Phase A / F1 scope) interacting with the SHA-256 random oracle (`≤ Q_H` queries) and the Poseidon2 permutation oracle (`≤ Q_P` queries), submitting `≤ k` committed Pool transactions.
   - **Work metric**: query vector `(Q_H, Q_P, k)` for `A`, and `Q_P_tot = Q_P + 8,081 · k` for the reduction `B = (A, Pool, E)` (exact `E` overhead in Poseidon2 queries is linear in `k` and independent of `Q_H` and Stage 2 polynomial algebra).
   - **Adequacy**: In this model, Stage 2's algebraic computation (`21,377,328` field-pair samples + 34 GS/RR calls) uses **zero** Poseidon2 queries and **zero** SHA-256 queries, so the Stage 4 bound `Q_P_tot ≤ Q_P + 8,081 · k` is **both necessary and sufficient** to close the M-F1-7 reduction.

2. **Standard Computational Model (Concrete Non-Ideal Poseidon2)**:
   - **Adversary**: time-bounded unaided adversary `A` running in `T_A` field/bit operations (with `Q_H` SHA-256 ROM queries and `k` Pool transactions).
   - **Work metric**: total reduction runtime `T_B = T_A + T_pool(k) + k · T_ext` (field/bit operations), where `T_ext` is dominated by Stage 1 (`O(Q_H)` log scan) and Stage 2 (34 GS/RR calls over `WideExact`, `21,377,328` sampled field pairs).
   - **Existing formal cost infrastructure in `proofs/foundations/core/`**:
     - `RawExtractorCostLedger.lean:96` (`Jobs.Bounded`), `RawExtractorCostComposedV2.lean:74-158` (`Parameters.attemptBudget`, `LedgerRefinement`), `RawExtractorParameterPolynomial.lean:50-77` (`attemptBudget_le_diagonal`), and `RawExtractorCostComposedBin.lean:26-89` (`LedgerRefinement e p Q`).
     - **Important existing obstruction theorems**: `RawRecordedInitialCutObstruction.lean:47` and `RawRecordedLogCostObstruction.lean:67-97` prove that `¬ LedgerRefinement e p` for any `Q`-independent parameter record `p`, because scanning an unbounded verifier oracle log cannot be bounded independently of the log length `Q`. That is why `RawExtractorCostComposedBin.lean:26` indexes `LedgerRefinement e p Q` by `Q`.
     - **Open gap for Standard Model**: discharging `LedgerRefinement e (params Q) Q` for the concrete Aspis R1 extractor (`GSConcreteInterpolation` + `RRFixedTapeRecovery`) is **not yet proved**; it is scoped as Stage B2 below.

---

## 5. Exact Bound Needed for the `M-F1-7` Reduction

In `proofs/end-to-end/E2EUtxoConservation.lean`, the adopted Poseidon2 error budget (4 hardness clauses: `nodeCompress`, `noteCommitment`, `ownerKey` collision resistance, plus `noteCommitment` zero-preimage resistance over `|M31Exact|^8 = (2^31 - 1)^8 > 2^247`) is:
$$\varepsilon_{\mathrm{P2CR}}(Q_{P,\mathrm{tot}}) = \frac{2\,Q_{P,\mathrm{tot}}^2 + Q_{P,\mathrm{tot}}}{2^{247}}.$$

With the extractor + Pool overhead `Q_P_tot = Q_P + 8,081 · k`, `E2EUtxoConservation.lean` (`epsP2CR_with_extractor_overhead_le_2pow100`) **already proves** the exact `2^-100`-normalized bound:
$$\forall\, Q_P \le 2^{100},\; k \le 2^{100}: \qquad \varepsilon_{\mathrm{P2CR}}(Q_P + 8{,}081\,k) \le 2^{-20} \cdot \frac{Q_P + k}{2^{100}}.$$

Even with the unoptimized literal bound (`8,081×` overhead per transaction, no CSE), we retain **20 bits of safety headroom** below `2^-100` at the extreme budget `Q_P = k = 2^100` (and for any realistic budget such as `Q_P ≤ 2^64, k ≤ 2^30`, `ε_P2CR ≤ 2^-118 ≪ 2^-100`).

For Stage B2 (standard computational model), any concrete polynomial bound `T_ext(Q_H) ≤ c_0 + c_1 · Q_H` with `c_0 ≤ 2^45` field ops and `c_1 ≤ 2^10` suffices to keep `(T_A + k · T_ext)^2 / 2^247 ≪ 2^-100` for realistic adversary budgets (`T_A ≤ 2^60, k ≤ 2^20`).

---

## 6. Staged Proof Plan (Zero New Axioms)

### Stage B1 — Poseidon2 Query-Cost Theorem (Closes Ideal-Permutation `M-F1-7`)
Estimated scope: **~250–400 lines of Lean**, zero HVZK-cone rebuild required if layered over `SpendRelation.checkM31` once the HVZK soundness cone is replayed.

1. **Instrument `SpendRelation.checkM31`** (`SpendRelationCost.lean`):
   - Define a pure counter-returning mirror `checkM31WithP2Count : Public M31Exact → Wspend → Bool × Nat` that mirrors `SpendRelation.checkM31`, `R1InputWitnessCheck.check`, and `R1AppendPath.pathPrefix`, incrementing the counter by `1` at every `R0P.poseidonPermutation` call.
   - Prove:
     - `checkM31WithP2Count_fst : (checkM31WithP2Count pub w).1 = SpendRelation.checkM31 pub w` (by definitional unfolding);
     - `checkM31WithP2Count_snd_le_80 : (checkM31WithP2Count pub w).2 ≤ 80` (by case split on `pub.variant` and `carry < 20`).
2. **Lift across `CandidateListWitnessExtract` and `LiteralComputedCandidateExtract`**:
   - Define `extractWithP2Count` summing `checkM31WithP2Count` over the scanned prefix of `candidates`.
   - Apply the already-proved `CandidateListWitnessExtract.scanCount_le_100` (`CandidateListWitnessExtract.lean:41`) and `GSConcreteInitialRuntimeJointCandidates.jointCandidates_length_le_100` (`GSConcreteInitialRuntimeJointCandidates.lean:26`) to prove:
     `extractWithP2Count_le_8000 : p2Count ≤ 8000`.
3. **Prove Stages 1–3 make `0` Poseidon2 queries and `0` SHA-256 oracle queries**:
   - `RawCutWordsFromRunExecutable.extractFromRun`, `GSConcreteByteDecoderBank.run`, and `GSConcreteInitialRuntimeJointCandidates.jointCandidates` are already total pure Lean functions whose types do not take a Poseidon2 or SHA-256 oracle; packaging the full pipeline in a `QueryCostedExtractor` structure proves `p2Queries ≤ 8000` and `sha256Queries = 0` directly from steps 1–2.
4. **Compose over `k` accepted terminal spends**:
   - Sum over the `≤ k` terminal spends in `events` plus `≤ 81 · k` Pool compressions to obtain `Q_P_tot ≤ Q_P + 8081 * k`, directly feeding `utxo_conservation_from_poseidon2_cr` and `epsP2CR_with_extractor_overhead_le_2pow100` in `E2EUtxoConservation.lean`.

### Stage B2 — Full Standard-Model Runtime Bound (`LedgerRefinement`, Post-F1 Hardening)
Estimated scope: **multi-week focused campaign** (not needed for the ideal-permutation M-F1-7 theorem, required if dropping the ideal-permutation model for concrete Poseidon2).

1. **Target the `Q`-parameterized interface**: instantiate `RawExtractorCostComposedBin.LedgerRefinement e (params Q) Q` (`RawExtractorCostComposedBin.lean:26`), respecting the log-length obstruction proved in `RawRecordedLogCostObstruction.lean:97`.
2. **Stage 1 log-scan accounting**: wrap `RawCutWordsFromRunExecutableBin.extractFromRun` with an explicit read counter bounded linearly in `Q` (recorded oracle log length).
3. **Stage 2 `Jobs.Bounded` refinement**: refine `GSConcreteInterpolation` and `RRFixedTapeRecovery.recover` into `RawExtractorCostLedger.Jobs` (`RawExtractorCostLedger.lean:96`) at the fixed Aspis R1 parameters (`29` initial calls at `N = 2^20, deg = 1025, ℓ = 112, t = 149`; `5` final calls at `N = 2^18, deg = 256, ℓ = 112, t = 149`; `21,377,328` pair samples).
4. **Stage 3–4 arithmetic accounting**: count field operations in `runtimeKeep` and `SpendRelation.checkM31` (at most `100 × 80 × (~400 M31 ops/perm) ≈ 3.2 × 10^6` field ops per spend — negligible next to Stage 2).
5. **Conclude explicit polynomial bound**: apply `RawExtractorParameterPolynomial.attemptBudget_le_diagonal` (`RawExtractorParameterPolynomial.lean:55`) and `RawExtractorCostComposedBin`'s composition theorem to obtain a concrete `T_ext(Q)` with **zero new axioms**.

---

## 7. Phase B HVZK-Cone Blocking Audit (`gm-e2ef17b`, Verdict: `COST=BLOCKED`) — SUPERSEDED by Phase D (`e2ef17d`): Stage B1 compiled on the HVZK cone root; see `M-F1-7-RESULT.md` §§18-20

Before compiling Stage B1 on the target HVZK pin (`codex/hvzk-pin-20261209`, commit `e2463e06235`) against the read-only `pin3` object cache (`OFFLOADS/pnland-ed79a5b0bb9/stage/objects`, built from `main 2e674fa393c`), we traced the exact `SELECTION-PIN-NEXT.tsv` transitive import graph of every extractor module against all 80 `.lean` files modified in `2e674fa393c..e2463e06235`.

### 7.1 Finding: Not in `HVZK-PIN-STEP1.md` §3.3 Emitted Cone, **Blocked** by 3 Modified `R0P` Model Imports in Step 2

- In `HVZK-PIN-STEP1.md` §3.3 (which counted only transitive importers of the 4 Aeneas-emitted files `AspisX1.{Funs,Types}` and `ProverAspis.{Funs,Types}`), `GSByteJointSpendExtractor*` do **not** appear because they do not import `AspisX1` or `ProverAspis`.
- **However**, in Step 2 of `codex/hvzk-pin-20261209` (`15762bf2f90` / `e2463e06235`, adopting the muted-copy `R0P` model flagged in `HVZK-PIN-STEP1.md` §3.4 & §5 Step 2.2), **three foundational `R0P` modules inside `GSByteJointSpendExtractor`'s transitive import closure were modified**:
  1. **`R0P.Copy`** (`proofs/foundations/core/R0P/Copy.lean`) — changed `copyResidual` to `copyDenomProd * copyResidualUnmuted`.
  2. **`R0P.LogUpChain`** (`proofs/foundations/core/R0P/LogUpChain.lean`) — updated `logupL1` for muted `copy_holds_iff`.
  3. **`R0P.SemDegFamilies`** (`proofs/foundations/relayer-updates/R0P/SemDegFamilies.lean`) — updated `vdeg_copyResidual` (`9 → 17`) and `vdeg_copyEvaluate` (`10 → 18`).

### 7.2 Exact Dirty-Cone Counts and Shortest Blocking Import Chains

| Module | Directly Changed? | Total Deps | Blocking Changed Roots | Dirty Modules in Cone | Shortest Blocking Chain(s) |
|---|---|---:|---|---:|---|
| **`GSByteJointSpendExtractor`** | No | 736 | `R0P.Copy`, `R0P.LogUpChain`, `R0P.SemDegFamilies` | **148** | `→ LiteralComputedCandidateExtract → LiteralTerminalListExtract → CandidateListWitnessExtract → R1CandidateBaseProjection → R0P.SemView → R0P.Copy`; `→ ... → LiteralTerminalCandidate → ... → R0P.SemClosed → R0P.LogUpChain`; `→ ... → R0P.SemVirtualDeg → R0P.SemDegFamilies` |
| **`GSByteJointSpendExtractorCompleteness`** | No | 737 | `R0P.Copy`, `R0P.LogUpChain`, `R0P.SemDegFamilies` | **149** | `→ GSByteJointSpendExtractor → ...` |
| **`LiteralComputedCandidateExtract`** | No | 687 | `R0P.Copy`, `R0P.LogUpChain`, `R0P.SemDegFamilies` | **147** | `→ LiteralTerminalListExtract → ...` |
| **`CandidateListWitnessExtract`** | No | 256 | `R0P.Copy` | **43** | `→ R1CandidateBaseProjection → R0P.SemView → R0P.Copy` |
| **`R1ListWitnessExtract`** | No | 255 | `R0P.Copy` | **42** | `→ R1TraceWitnessExtract → ... → R0P.Semantics → R0P.PositivityChain → R0P.Copy` |
| **`R1TraceWitnessExtract`** | No | 254 | `R0P.Copy` | **41** | `→ R1ConcreteSpendExtraction → ... → R0P.Semantics → R0P.PositivityChain → R0P.Copy` |
| **`SpendRelation`** | No | 44 | `R0P.Copy` | **23** | `→ R1SpendAppendBinding → SpendAppendBinding → R1AppendPath → R1AppendCopyLinks → R0P.CopyInputLinks → R0P.Semantics → R0P.PositivityChain → R0P.Copy` |
| **`R1InputWitnessCheck`** | No | 37 | `R0P.Copy` | **18** | `→ R1InputWitnessCore → R1InputPairSelection → R1SpendSemantics → R0P.SemAssembly → R0P.Extraction → R0P.CopyInputLinks → R0P.Semantics → R0P.PositivityChain → R0P.Copy` |
| **`R1AppendPath`** | No | 24 | `R0P.Copy` | **9** | `→ R1AppendCopyLinks → R0P.CopyInputLinks → R0P.Semantics → R0P.PositivityChain → R0P.Copy` |
| **`R0P.Semantics`** | No | 17 | `R0P.Copy` | **3** | `→ R0P.PositivityChain → R0P.Copy` |
| `GSConcreteByteDecoderBank` (Stage 2) | No | 149 | *(none)* | **0** | Clean on `pnland-ed79a5b0bb9` |
| `GSConcreteInitialRuntimeJointCandidates` (Stage 3, `jointCandidates_length_le_100`) | No | 242 | *(none)* | **0** | Clean on `pnland-ed79a5b0bb9` |
| `R0P.Core`, `R0P.Poseidon` | No | 1 / 5 | *(none)* | **0** | Clean on `pnland-ed79a5b0bb9` |

### 7.3 Why Stage B1 Is Reported `COST=BLOCKED` (Not Faked)

1. Compiling an instrumented cost count over the **actual** `GSByteJointSpendExtractor.extract` (or even `SpendRelation.checkM31`) on the target HVZK pin `e2463e06235` requires either rebuilding a **148-module dirty cone** (23 modules even for `SpendRelation` alone) — forbidden by the quiet-host no-cone-rebuild rule — or importing stale pre-HVZK `pin3` `.olean`s built against unmuted `R0P.Copy`/`R0P.LogUpChain`/`R0P.SemDegFamilies`.
2. Writing an unlinked mirror of `checkM31` / `GSByteJointSpendExtractor.extract` would violate the requirement to define the cost as an explicit instrumented count over the actual extractor definition, not a separate model that could disagree with it.
3. **Unblocking condition**: as soon as the HVZK `.olean` root for `e2463e06235` (containing the 148 rebuilt modules up to `GSByteJointSpendExtractor`) is sealed, Stage B1 (§6 above: `checkM31WithP2Count` with `fst = SpendRelation.checkM31`, `snd ≤ 80`, lifted via `CandidateListWitnessExtract.scanCount_le_100` to `≤ 8,000` literal Poseidon2 perms / `0` SHA-256 queries per spend and `Q_P_tot ≤ Q_P + 8,081 · k`) compiles in a single standalone file (~300 lines) with zero edits to any upstream module.
