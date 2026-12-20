# Independent Referee Audit of Lean Pass 8

## Executive summary

I audited all 40 new Lean 4.32.0 modules in Pass 8 (`docs/v2-128/lean/P8/*.lean`), the 11 modified earlier modules (`docs/v2-128/lean/P5/Joint.lean`, `P6/Attempts.lean`, `P6/Schedule.lean`, `P6/Stop.lean`, `P7/Air.lean`, `P7/Balance.lean`, `P7/Contexts.lean`, `P7/Privacy.lean`, `P7/Sampling.lean`, `P7/Sites.lean`, and `P7/Tables.lean`), and the two updated referee probe files (`docs/v2-128/lean/Referee/P6Probe.lean` and `Referee/P7Probe.lean`). I checked every Pass 8 claim independently against the residual gaps in [REFEREE-LEAN-P7.md](REFEREE-LEAN-P7.md), the analytical protocol specification in [PROOF128.md](PROOF128.md), and the V2 Rust source overlays (`f5w24_statement.py`, `f5h_security.py`, `f5h_privacy.py`, `f5_core.py`, `bincu_gaff.py`, `bincu_opt3_terminal.py`, `v2_zkfix_seed.py`, and `crates/aspis-prover/src/state_only_entropy.rs`), without relying on the classifications in [LEAN-P8.md](LEAN-P8.md). I recompiled all 206 targets from the Pass 8 dependency closure sequentially one file at a time (`lake env lean -M6144 -j1`), together with 11 new joint-satisfiability and exact-arithmetic referee probes in [Referee/P8Probe.lean](lean/Referee/P8Probe.lean). Every target exited with status `0`, zero swaps, zero `sorry`, and `#print axioms` output restricted to subsets of `[propext, Classical.choice, Quot.sound]`.

Pass 8 genuinely closes five earlier mathematical gaps: the Poseidon off-cube evaluation defect in `Payment.atPoint`, the missing semantic partial-sum polynomials and adaptive strategy registration in the interactive IOP model (`Payment.interactive`), master-draw tree-seed derivation in the cached random oracle without any nonce-injectivity assumption (`Derivation.cached` and `Derivation.treeLaw`), exact row-0 and row-1023 balance projections replacing the noncomputable `leftInverse` retraction (`P6/Attempts.lean`, `P7/Balance.lean`, and `P7/Sampling.lean`), and the algebraic derivation of `offset` and `Directions` (`Concrete.offsetLaw` and `Trial.paymentDirections`) together with Lean-checked exact campaign privacy crossings (`Campaign.crossings`). Pass 8 also simplifies the F9 joint rank obligations via the compression bounds `2h + d ≤ finrank(spare)` and `rank(joint) ≤ 2u + 92`.

Target not yet established. Classical attack-work security above 128 bits without grinding for Aspis V2 verification and pool settlement in one Solana transaction within 1,300,000 CU remains open across the unclosed obligations listed in Section 8.2, which are byte-oracle registration (`Strict.paymentBound`), full V2 shared-oracle wiring (`Wiring` and `Program` across all 151,520,064 sites), concrete F9 rank certificates (`119`, `209`, `91`, and `unrestricted ≤ 209`) with polynomial screens, extraction cost metering (F6), unified Lean 4.36 BCH+25 discharge, concrete `Geometry`/`Codes D`, and source-to-model refinement.

---

## 1. Audit of F5 `atPoint` defect and re-derivation

In Pass 7, `Payment.atPoint` (`P7/Air.lean`) evaluated the seven Poseidon lanes at non-Boolean extension points as a linear combination of Boolean-row evaluations, whereas V2's verifier (`evaluate_poseidon24_quad_f` in `f5w24_statement.py:2046-2229`) mixes the 16 local row selectors into the round constants inside the degree-5 S-boxes and multiplies externally by the sum of block selectors `0..56`.

Pass 8 defines `localSelector`, `blockSelector`, `block`, `fullRC`, `quadRC`, `doubleRC`, `externalRound`, `internalRound`, `fourRounds`, `twoRounds`, and `evaluatePoseidon24Quad` in `P8/Poseidon.lean:10-65`, and edits `P7/Air.lean:40-48` in place so that lanes `j < 7` call `evaluatePoseidon24Quad (localSelector x) (block x) (state 0) (state 1) (state 2) j.val`. I verified this replacement in four independent ways.

1. **Line-by-line comparison against the Rust overlays.** I checked all `8 × 24` full round constants and `22` partial round constants in `P6/Parameters.lean:17-51` against `EXTERNAL_INITIAL_24`, `EXTERNAL_FINAL_24`, and `INTERNAL_24` in `f5w24_statement.py:20-80`, finding exact equality on every entry. I confirmed that `INTERNAL_SHIFTS_24` (`f5w24_statement.py:374-376`) is `[0, 1, ..., 22]`, matching `2^(i - 1)` in `P8/Poseidon.lean:37`. I checked `pack_base4` (`f5_core.py:289-303`) modulo `X^5 - X - 6`, confirming exact agreement with `Payment.pack` (`P6/Poseidon.lean:54-55`). I also checked `Selectors24::expand` (`f5w24_statement.py:2365-2392`) and the `eval_full_24_f` optimisation in `bincu_opt3_terminal.py:601-641`, confirming that both compute identical field polynomials to `localSelector`, `block`, and `evaluatePoseidon24Quad`.
2. **Exact-arithmetic testing at random `F^10` points.** In exact Python arithmetic over `F = M[X]/(X^5 - X - 6)`, I evaluated both the literal translation of `P8/Poseidon.lean` and the literal translation of `evaluate_poseidon24_quad_f` (`f5w24_statement.py:1918-2229`) on 20 independent pseudo-random full extension points `x ∈ F^10` paired with random 27-column openings `(z, succ_z, xor12_z, aux) ∈ F^75` (using a fixed seed `20261218`), plus the Pass 7 counterexample `probePoint = (0,0,0,0,0,0,0,0,1,2)`. All 7 Poseidon lanes matched exactly on every trial (`20/20` random points, `140/140` quintic lane evaluations, and `probePoint` lane 6 giving `(1330905099, 1409021205, 959247645, 0, 0)`).
3. **Second non-Boolean formal Lean probe with nonzero openings.** `P8/Agreement.lean:53-77` proves `f5_air_atPoint_poseidon_agreement` only at zero openings `a = 0` on `probePoint`. In [Referee/P8Probe.lean](lean/Referee/P8Probe.lean#L144-L214), `f5_atPoint_nonzero_nonbool_probe` tests a second non-Boolean point `x = (1,0,0,0,0,0,0,0,1,2)` (where `block x = 1` via block 32 and local rows 2 and 3 carry weights `-1` and `2`) with nonzero state openings `z[0] = 7` and `aux[0] = 11`, proving in Lean that lane 6 computes `fourRounds` with mixed constants inside the fifth power and yields word 0 equal to `11 + (7 - c_0 + 2 c_4)^5 = 799,527,518 (mod p)`, distinct from the old linear-average value `1,636,471,889`.
4. **Re-derivation of every dependent result.** Because `P7/Air.lean:40-48` was modified in place, every downstream module importing `P7.Air` (`P7/Tables.lean`, `P7/Transfer.lean`, `P8/Agreement.lean`, `P8/Opening.lean`, `P8/RowIdentity.lean`, `P8/TerminalDegree.lean`, `P8/Total.lean`, `P8/Affine.lean`, `P8/Strategy.lean`, `P8/Interactive.lean`, and `Referee/P7Probe.lean`) was recompiled against the corrected `atPoint`. `P8/Boolean.lean:83-90` (`poseidonBit`) and `P8/RowIdentity.lean:64-84` (`rowIdentity`) prove that the corrected `atPoint` still agrees with the Boolean-row table `rows s z t (rowOrder r) j` on all `1,024 × 33` entries, and `P8/RoundDegree.lean:100-135` (`roundD`) and `P8/TerminalDegree.lean:52-79` (`laneD`, `terminalD`) re-prove the degree bounds `26` per lane and `27` for `terminalAt` directly on the nonlinear `evaluatePoseidon24Quad` formula. Note that Pass 8 also edited `Referee/P7Probe.lean` to replace the superseded mismatch diagnostic with `Payment.f5_air_atPoint_poseidon_agreement`.

Assessment of (a): **genuinely closed** (classified **NOT AN ISSUE** in the mathematical model; correspondence with the compiled Rust verifier remains by inspection and exact differential testing rather than Charon/Aeneas refinement).

---

## 2. Audit of semantic partial sums, adaptive strategy, and `ReaderGap`

### 2.1 Full statements and registration status

Pass 8 closes the eighth missing field of `Tables` (`SemanticTests.partialSums`) and replaces Pass 7's fixed-transcript `strategy` with an adaptive prover strategy inside the interactive IOP model.

- **Partial sums (`P8/Partial.lean:16-119`, `P8/Opening.lean:103-107`, `P8/Total.lean:56-63`).** For any function `f : (Fin 10 → F) → F` of individual univariate degree at most `27` (`Individual f`), `remainingSum f n r = (∑ b : Bits, f (splice n r b)) / 2^n` satisfies `sumBoundary`, `sliceSum` (degree at most `27`), `partialEval`, and `partialChain`, which builds a causal 10-round `Chain` from `∑ b, f (bitPoint b)` to `f r`. Across `P8/Degree.lean`, `P8/RoundDegree.lean`, `P8/PaymentDegree.lean`, `P8/TerminalDegree.lean`, and `P8/Opening.lean`, Pass 8 proves `Individual (summand s t z θ y μ η)` (`stateD ≤ 1`, `nextD ≤ 10`, `maskD ≤ 27`, `roundD ≤ 26`, `paymentD ≤ 20`, `helperD ≤ 18`, `laneD ≤ 26`, `terminalD ≤ 27`). Across `P8/Boolean.lean`, `P8/Shifts.lean`, `P8/RowIdentity.lean`, `P8/Mask.lean`, `P8/Interp.lean`, and `P8/Total.lean`, Pass 8 proves `answersAt` (`terminal ... (trueAnswers ...) = summand ...`) and `booleanTotal` (`∑ b, summand ... (bitPoint b) = trueTotal ... booleanRows v`), including the mask sum `512 ∑_i (2 d_{i,0} + ∑_{j=1}^{27} d_{i,j})` (`P8/Mask.lean:35-46`).
- **Adaptive strategy and interactive extraction (`P8/Adaptive.lean:15-92`, `P8/Strategy.lean:13-43`, `P8/Interactive.lean:10-16`).** `adaptiveStrategy` feeds each stage of `fixedStrategy` the prefix transcript `run D m P (extend D j h)`, and `truthAt` populates the 469 candidate partial-sum tables using `partialPoly (individual ...)`. Because `candidates` depends only on the committed base and helper columns determined before `.masked` (`sameList`, `P8/Strategy.lean:24-28`), `Payment.registration` proves `Tables D (completeAir s D) m (run D m P w) w (strategy D s C₀ P) booleanRows (links s)` with zero `semanticChain` hypothesis. `Payment.interactive` (`P8/Interactive.lean:10-16`) then invokes `Concrete.exact_registered` to prove:

$$\Pr_{w}\bigl[\mathrm{Unexplained}\; D\; (\mathrm{completeAir}\; s\; D)\; m\; (\mathrm{run}\; D\; m\; P\; w)\; w\; \mathrm{scan}\; \mathrm{perm}\; (\mathrm{relation}\; s\; D)\bigr] \le R < 2^{-133}$$

for every `D : Geometry M F G`, `s : Payment.Statement`, `C₀ : Codes D`, `P : Prover D m`, `scan : Scan`, and `bch : BCH25_Theorem_4_6 G`.

Thus registration is **genuinely discharged in the interactive IOP model** (`Payment.interactive`), while **still assumed in the byte-oracle Fiat-Shamir model** (`Strict.paymentBound` at `P7/Transfer.lean:82-100`). Furthermore, `Payment.interactive` still leaves `D : Geometry M F G`, `C₀ : Codes D`, and `bch : BCH25_Theorem_4_6 G` (in Lean 4.32.0) as abstract parameters.

### 2.2 Independent assessment of `ReaderGap.lean` against V2's real wire format

`P8/ReaderGap.lean:23-41` defines `changed D aux T`, which replaces the `.masked` sent polynomials returned by `aux : Auxiliary D X` with `different (T.semantic j)` (zero if nonzero, one if zero) while leaving all other fields of `aux`, `calls`, `l`, `T`, and `w` unchanged. `Strict.unchanged` (`P8/ReaderGap.lean:30-36`) proves that `Decoded D g (readPrefix D layout g Payload.decode (changed D aux T)) calls l T w` still holds, and `Strict.incompatible` (`P8/ReaderGap.lean:38-41`) proves that no `bits` and `links` can then satisfy `Tables` whenever `T` has a listed in-code candidate.

I inspected both the Lean decoder (`P5/Reader.lean:41-61`, `P5/Recovery.lean:48-58`) and V2's actual Rust wire format and transcript absorption order (`PROOF128.md:75-95, 129`, `bincu_gaff.py:345-368, 905-967, 974-1007, 1036-1188, 1270-1275, 1629, 1739`, and `f5h_security.py:575-598`).

- **In V2's real byte format, there is no malleability or binding gap.** `read_state_f5` (`bincu_gaff.py:1125-1188`) absorbs the public statement and `c1_root` into the initial SHA-256 state, absorbs each 5-byte tagged record header and payload for rows `0..16` (including the 20-byte `mask_sum` at row `16` before deriving `eta`), and in each semantic sumcheck round `row = 17..26` absorbs the entire 545-byte record (`[2, LE32(540)]` plus 27 canonical `F` coefficients `(c_0, c_2, ..., c_27)`) via `hash.digest(&[&state, &[0, 0xa0 + row], record])` (`bincu_gaff.py:1164`) before squeezing the round challenge `x = ordinary_sample_f(hash.digest(&[&absorbed, &[1]]))` and advancing `state = hash.digest(&[&absorbed, &[2]])`. Inside `wide_round_f5` (`bincu_gaff.py:1065-1076`), the single omitted linear coefficient `c_1` is uniquely determined by `running - 2 c_0 - ∑_{j=2}^{27} c_j`, where `running` is determined by prior absorbed records and challenges. The same absorb-before-squeeze discipline holds at row `27` (120 evaluations), row `30` (90 OOD endpoints), row `31` (`inactive`), row `32` (`round0`), row `33` (`folded_root ∥ round1`), row `34` (`final_message`), row `49` (two `G` claims), and rows `50..55` (final quadratic rounds). Altering any sent polynomial without changing the transcript hash requires a SHA-256 collision.
- **Why `ReaderGap.lean` succeeds in Lean.** In `P5/Reader.lean:41-61`, `partialMessages` hardcodes `total := 0`, `semantic _ := zeroPoly _ _`, `answers := 0`, `inactive := 0`, `first := zeroPoly _ _`, `second := zeroPoly _ _`, and `certificate _ := zeroPoly _ _`, deferring all round polynomials to an unconstrained callback `aux : Auxiliary D X`. In `P5/Recovery.lean:48-58`, `Decoded` checks `Inputs` only on non-sequence stages `i ≠ .masked, .finalRounds` and never checks that `aux` agrees with the absorbed bytes in `(calls .masked j.val).bytes` or `(calls .finalRounds j.val).bytes`.

Therefore `ReaderGap.lean` is **purely a Lean-interface gap**, not a real malleability or binding vulnerability in V2's byte format. Discharging `registration` in `Strict.paymentBound` still requires replacing `readPrefix`/`Auxiliary` with a concrete sequential prefix parser that decodes every absorbed round record from the byte log and binds each round polynomial and previous challenge to the transcript prefix.

---

## 3. Audit of F8: master-draw tree seeds and stopped-observation bounds

### 3.1 Master-draw derivation without nonce injectivity

Pass 8 models Stages 0 through 3 of V2's tree-seed derivation in `P8/Derivation.lean:8-95`, `P8/Pin.lean:10-95`, `P8/SeedLaw.lean:8-88`, and `P8/TreeInputs.lean:8-84`.

- **Byte layout and causality.** Starting from one uniform 256-bit private draw at slot `(0, 0)` (`request ... (0, 0) = none`), `Derivation.program` issues 79 causal byte queries across `Fin 8 × Fin 10` on the cached oracle after prefetching the 2,037-byte public statement (`derive p h`, `P8/Derivation.lean:86-88`): seven retry seeds (`"UNPROVED:V2:F5W24:RETRY" ∥ master ∥ [i]`), per-attempt `nonce`, `entropy`, and `secret` digests (`fixture-mask-nonce`, `fixture-field-entropy`, `fixture-leaf-seed`), `pre` (`PRIVATE-ATTEMPT`), `bindDomain` (`private-attempt-binding:v1` with the tag-73 descriptor), `master` (`salt_seed_i`, tag `0x7d`), and the three tree seeds (`0x71`, `0xf1`, `0x72`) per attempt = 24 tree seeds (`salts`). I verified the domain tags and byte layouts against `v2_zkfix_seed.py:127-139`, `v2_worst_harness.py:103-107`, `f5h_privacy.py:393-398`, and `crates/aspis-prover/src/state_only_entropy.rs:62-64, 791-809`.
- **Removal of nonce-injectivity assumption.** `Derivation.cached` (`P8/SeedLaw.lean:75-87`) bounds total variation distance between any probabilistic observation `k (derive p h w).1` of all 80 words and the independent uniform tape `experiment k` by `(56 + 80 * (a + 1)) / 2^256`, with **no** `Function.Injective` premise on nonces. `Derivation.treeLaw` (`P8/TreeInputs.lean:25-37`) projects onto all 24 tree seeds jointly with the exact same bound. The numerator counts `C(8, 2) = 28` pairs of attempt seeds (`j = 0`), `28` pairs of nonces (`j = 1`), and `80 * (a + 1)` possible hits of the protecting word (`source i`) against the `a` prior history queries plus the prefetched statement query (note that slot `(0, 0)` makes no oracle call, so `80 * (a + 1)` is conservative by `a + 1` over `79 * (a + 1)`). `Derivation.differentDomain` (`P8/TreeInputs.lean:48-60`) separates all derivation query lengths (`56, 2106, 2109, 2105, 2152, 280, 138, 142`) from all 150,994,920 Merkle tree query lengths (`36, 66, 194, 546`), and `jointSeparation` proves joint injectivity on `Slot ⊕ Site` assuming distinct tape words and tree labels.
- **Exact row-0 `D` and row-1023 `H` balancing wired into `PrivateDraws`.** Pass 8 updates `P7/Balance.lean:29-42` (`correctionRow 0 = 1023`, `correctionRow 1 = 1023`, `correctionRow 2 = 0`, matching `derive_balanced_h_padding` and `derive_balanced_d`) and replaces the noncomputable `leftInverse` retraction in `P6/Attempts.lean:29-48` with an explicit `Projection` structure wired via `trialProjection` (`P7/Sampling.lean:15-23`) through `P6/Schedule.lean`, `P6/Stop.lean`, `P7/Sampling.lean`, `P7/Privacy.lean`, `P7/Contexts.lean`, and `P5/Joint.lean`.

### 3.2 Exact recomputation and remaining F8 gaps

Recomputing the comparison bound `ε_comp(a) = (56 + 80(a + 1)) / 2^256` and the stopped-observation bound `ε_stop(a) = ε_comp(a) + 8(3/2^256 + 29595/2^496) + 24576(r/2^256)^2 + 2176 A` (`P8/SeedPrivacy.lean:22-36`, `P8/Context.lean:63-70`) in exact rational arithmetic (`fractions.Fraction`) gives:

| Prior queries `a` | `ε_comp(a)` (`-log₂`) | `ε_stop(a)` (`-log₂`) | Dominant term in `ε_stop(a)` |
|---:|---:|---:|---|
| `0` | `248.912537` | `143.912537` | `2176 A ≈ 2^-143.912537` |
| `1,000` | `239.709837` | `143.912537` | `2176 A ≈ 2^-143.912537` |
| `2^96` | `153.678072` | `143.910881` | `2176 A` (`ε_comp ≈ 2^-153.68`) |
| `2^120` | `129.678072` | `129.677997` | `80 a / 2^256` |
| `2^128` | `121.678072` | `121.678072` | `80 a / 2^256` |

Three concrete F8 gaps remain open despite these closures:

1. **The 24 derived tree seeds are unused inside `cachedStopped` and `seedComparison`.** In `P8/SeedSchedule.lean:67-112`, `runRows` reads only the three zero-check digests `(i, 1), (i, 2), (i, 3)` from the derived `Tape` via `gate` and then samples `expanded` from an independent `uniformOfFintype (Forest.Expanders → Digest)` and `Trial.Pool` from an independent `uniformOfFintype Trial.Pool`. Neither the 24 tree seeds `(i, 7..9)` nor the actual leaf-salt expander (`salts`) nor Merkle hashing is executed inside `cachedStopped` or `seedComparison`.
2. **Missing `0x7e` and `0x7f` expander seeds and 525,144 non-tree byte keys.** In the real V2 prover (`f5h_privacy.py:375-386`), each attempt also derives `private_trace_seed` (tag `0x7e`, feeding `apply_hiding_noise_24`) and `private_col_seed` (tag `0x7f`, feeding `derive_balanced_d` and `derive_balanced_h_padding`) from `reserved.derive_pool_v1_leaf_salt_with_digest`, neither of which appears in `P8/Derivation.lean`. Likewise, the 525,144 non-tree expander and transcript calls still lack concrete byte-string encodings and joint domain-separation proofs.
3. **`seedComparison` is not connected to `paymentContext`.** `P8/Context.lean` proves `paymentContext` (lines `56-61`, using `Observer.observe` on an abstract `Circuit` over `Draw`) and `seedComparison` (lines `63-70`, stopping before post-derivation cache queries) as two separate theorems without a unified causal byte program combining derivation, expanders, Merkle trees, transcript, and post-call adversary queries.

---

## 4. Audit of campaign privacy and `Context` obligations

### 4.1 Full statement, exact formula, and recomputed crossings

`V2.ZK.Campaign.exactFormula` (`P8/Crossings.lean:26-33`) proves that for every `n, q, k, p : ℕ`, with `B = 2^28`, `U = 2^256`, `f = (2^31 - 1)^5 = 45,671,926,060,252,476,630,107,084,286,792,841,360,213,803,007`, `r = U mod f = 381,116,250,383,543,610,507,298,442,165,971,595,567,872` (`Campaign.remainder`), `⌈U/f⌉ = 2,535,301,206,359,416,914,826,800,145,153` (`Campaign.ceiling`), `A = ⌈U/f⌉ / U`, and `Q = q + 1369k + B(p + (n - 1))` (using truncated natural subtraction `n - 1 = max(0, n - 1)`), the proved total-variation bound in `Campaign.many` (`P7/Contexts.lean:42-48`) is:

$$\varepsilon(n,q,k,p) = \min\Bigl\{1,\; n\Bigl[\frac{B^2 + 2B(Q+1)}{U} + 8\Bigl(\frac{3}{U} + \frac{29595}{2^{496}}\Bigr) + 24576\Bigl(\frac{r}{U}\Bigr)^2 + 2176 A\Bigr]\Bigr\}.$$

`Campaign.crossings` (`P8/Crossings.lean:35-41`) proves all four exact inequalities against `2^-128` inside Lean (`norm_num`), and independent exact rational recomputation (`fractions.Fraction`) matches every reported digit:

| `q` | `n` | `k, p` | Exact `ε(n, q, 0, 0)` | `-log₂ ε` (exact) | Rounded | Lean `Campaign.crossings` |
|---:|---:|---:|---:|---:|---:|---|
| `2^96` | `7` | `0, 0` | `2.571727401459 × 10^-39` | `128.192457973` | `128.192458` | `ε < 2^-128` |
| `2^96` | `8` | `0, 0` | `2.939117030239 × 10^-39` | `127.999812895` | `127.999813` | `2^-128 < ε` |
| `0` | `61,680` | `0, 0` | `2.938691042352 × 10^-39` | `128.000022011` | `128.000022` | `ε < 2^-128` |
| `0` | `61,681` | `0, 0` | `2.938738686500 × 10^-39` | `127.999998621` | `127.999999` | `2^-128 < ε` |

### 4.2 Which `Context` obligations are discharged and which remain uninstantiated

Pass 8 genuinely discharges four substantial algebraic and accounting obligations inside `Context.proof` (`P7/Contexts.lean:16-32`) via `Campaign.paymentContext` (`P8/Context.lean:56-61`):

1. **Batch offset (`P8/Offset.lean:47-106`, `P8/Batch.lean:20-51`).** `Concrete.offsetLaw` proves that for arbitrary `q : V G 1024`, `a : V F 414`, and surjective `basisPair p`, the centred displacement `baseDelta p q + (blocks p).active a` lies in `range (blocks p).whole` and has zero balance.
2. **Affine semantic response and pencil directions (`P8/Affine.lean`, `P8/Coefficients.lean`, `P8/MaskResponse.lean`, `P8/Computation.lean`).** `Payment.maskResponse` proves that `coefficients r (maskFunction u) = Honest.positive u` (matching the exact `0..269` / `270..279` index order of `maskCol` in `P6/Joint.lean:20-23`), `Trial.messageLaw` proves that varying balanced padding and mask shifts the 270 positive round coefficients by `maskPart + η • slope`, and `Trial.paymentDirections` derives `L` and `Directions` for `Trial.payment` on `Payment.relation s D` with no separate direction hypothesis.
3. **Deterministic observer law (`P8/Observer.lean:30-88`, `P8/Context.lean:38-54`).** `paymentCircuit` equips any `Program` and `alloc` with deterministic `Observer.observe`, and `observeLaw` proves `(uniformOfFintype Draw).map pc.observe = digests ...`.
4. **Cardinality accounting (`P8/Allocation.lean:10-35`).** `Observer.allocation` proves `Fintype.card (Labels internal radix) = Fintype.card (Draw × Labels remainingSlots radix)` with `523,824` observation words and `150,996,240` remaining words (totalling `151,520,064 < 2^28`, accounting for the 235 unused high bits per scan word via `High`), discharging both size inequalities (`remainingSlots ≤ internal` and `internal ≤ 2^28`).

However, `Campaign.paymentContext` (`P8/Context.lean:18-61`) and `Campaign.many` (`P7/Contexts.lean:42-48`) leave **all execution-level `Context` obligations uninstantiated for Aspis V2**:

- Concrete `e : Fin orderF ≃ F`, `node : Line₁ → M`, `D : Geometry M F G`, `s : Payment.Statement`, and `v : ValidTrace (Payment.relation s D)`.
- Realising `f : Trial.Family s D` (`batch, active, t, z, theta, y, mu` as functions of `(v, x, rest)`) from an actual V2 transcript execution rather than an abstract family parameter.
- Concrete `encode`, `error`, `failure`, and `session` (matching V2's proof serializer, abort outputs, and post-call real continuation).
- The full 151,520,064-site causal byte program `pg : Program Bytes radix internal`, query-order-consistent slot allocation `alloc` (`canAllocate` gives only a noncomputable cardinality bijection `Fintype.equivOfCardEq` that does not align byte queries with `Draw`), and initial state map `start`.
- The core shared-oracle wiring premise `wired : ∀ b, Wiring pc b` (`separate`, `protects`, `start`, `publicEntry`, `hidden` on all 151,520,064 sites).
- Simultaneous adaptive instantiation of `h : History Bytes radix a` and `budget : a + q ≤ Q + 1` across every step `j, l` (`j + l + 1 = n`) and state `x : S` in `Campaign.many`.

---

## 5. Audit of F9: rank compression and remaining conditional obligations

Pass 8 introduces an algebraic compression argument in `P8/Coordinates.lean`, `P8/Compression.lean`, `P8/RankBounds.lean`, and `P8/Upper.lean` that simplifies the concrete rank targets required for publication:

- Under `onto : Function.Surjective (basisPair p)` (derived on `Trial.Pool` from `¬Helpers.singular` by `helperPairOnto`, `P8/Coordinates.lean:37-55`), `Concrete.spareLower` (`P8/RankBounds.lean:80-86`) proves `2 * (helperMatrix p).rank + (maskW p).rank ≤ finrank F (range (blocks p).spare)` by projecting onto the 92 individual `D` observations (`maskW : Matrix (Fin 92) (Fin 744) F`) and embedding the `G`-column space of `helperMatrix` into the kernel of that projection.
- `Concrete.jointUpper` (`P8/Upper.lean:27-36`) proves `(jointMatrix p).rank ≤ 2 * (unrestricted p).rank + 92`, where `unrestricted : Matrix (Fin 254) (Fin 1024) G` is the full 1,024-column helper/folded matrix.
- `Concrete.rankInterval` (`P8/Upper.lean:38-45`) concludes `509 ≤ finrank F (range (blocks p).spare)`, `(jointMatrix p).rank ≤ 510`, and `(blocks p).Pass` whenever `209 ≤ (helperMatrix p).rank`, `91 ≤ (maskW p).rank`, and `(unrestricted p).rank ≤ 209`.
- `Trial.predictWords` (`P8/Publication.lean:14-21`) proves `Predict μ (fun i k => value e (j k) i.2) atom` for any injection `j : Fin n ↪ Fin 22`, and `Trial.fromRanks` (`P8/Publication.lean:39-99`) proves single-trial publication probability `> 0.9387089` and 8-trial failure probability `< 1992 / 10^13` directly from the four screens, their four chains, and `cert` (`ranks` outside the four failure events).

Despite this structural reduction, **every concrete numerical rank and screen certificate for V2 remains conditional**:

1. **Rank 119 (`(traceMatrix p).rank = 119`):** Still unproved (`traceMatrix` is `119 × 221` over `M`, so the upper bound `≤ 119` is automatic, while only `3 ≤ rank(traceMatrix)` from `P6/Minors.lean` is proved in Lean).
2. **Rank 209 (`209 ≤ (helperMatrix p).rank`):** Still unproved (only `64 ≤ rank(helperMatrix)` from `P6/Minors.lean` is proved in Lean).
3. **91-dimensional mask projection (`91 ≤ (maskW p).rank`) and rank 319 (`maskMatrix`):** `spareLower` eliminates the need to certify a `319 × 319` minor of `maskMatrix` (`416 × 744`) and its upper bound `320`, replacing them with `91 ≤ (maskW p).rank` (`92 × 744`). However, neither `91 ≤ (maskW p).rank` nor `319 ≤ (maskMatrix p).rank` is proved in Lean yet (only `64 ≤ rank(maskMatrix)` from `P6/MaskMinor.lean` exists). Note also that `fromRanks` still budgets the `mask` screen at degree `70,386` over `18` variables (sized for the 319-dimensional minor; a smaller degree from a `91 × 91` minor fits within that budget).
4. **Unrestricted rank upper bound (`(unrestricted p).rank ≤ 209`):** Still unproved. Since `unrestricted p` has `254` rows over `G`, establishing `rank ≤ 209` requires proving 45 linear row-dependence identities across the folded and dual rows of `unrestricted p`.
5. **Screens, chains, remaining `Predict` bounds, and `node`:** All four `Screen` structures (`lines`, `trace`, `helper`, `mask`), all four `Chain`s, the denominator-cleared polynomial matrices, their four nonzero determinant witnesses, the implication `cert`, the `Predict` bounds for the 21-line scan, 65-variable trace, and 18-variable circle/OOD schedules (beyond `predictWords` on the 22 digest words), and the concrete circle-line map `node : Line₁ → M` remain unproved hypotheses of `fromRanks`.

---

## 6. Before-and-after comparison and joint satisfiability probes

### 6.1 Before-and-after comparison of Pass 8 claimed discharges

| Area | Before (Pass 7) | After (Pass 8) | Independent referee assessment |
|---|---|---|---|
| **F5: `atPoint` off-cube Poseidon** (`P8/Poseidon`, `Agreement`, `P7/Air`, `Boolean`, `RowIdentity`, `RoundDegree`) | `atPoint` linearly averaged Boolean-row Poseidon residuals (`952,137,879 ≠ 1,330,905,099` at `probePoint`). | `atPoint` uses nonlinear selector-mixed `evaluatePoseidon24Quad`; `poseidonBit` and `rowIdentity` preserve Boolean rows; `roundD`/`terminalD` re-derive degrees `26`/`27`. | **Genuine closure in the Lean model.** Verified on 20/20 random `F^10` points and openings vs `f5w24_statement.py` and in Lean at a nonzero opening (`799,527,518`). Rust correspondence remains by inspection. |
| **F5: partial sums, adaptive strategy, `ReaderGap`** (`P8/Partial`..`Interactive`, `ReaderGap`) | `SemanticTests.partialSums` assumed (`semanticChain`); `Tables` only for fixed `T`; `registration` open in `Strict.paymentBound`. | `partialChain`, `individual`, `booleanTotal`, `adaptiveStrategy`, `Payment.registration`, and `Payment.interactive` (`≤ R < 2^-133`) proved without `semanticChain`; `ReaderGap` proves `Auxiliary`/`Decoded` incompatibility. | **Genuine closure in the interactive IOP model; byte-oracle `registration` remains open.** `ReaderGap` is purely a Lean `Auxiliary`/`Decoded` interface gap; real V2 wire absorbs every polynomial before squeezing. |
| **F8: master-draw seeds, row-0 `D` balance, stopped bound** (`P8/Derivation`, `Pin`, `SeedLaw`, `TreeInputs`, `SeedSchedule`, `SeedPrivacy`, `P7/Balance`, `P6/Attempts`) | `Forest.seeds` assumed fixed injective nonces on an isolated RF; `Balance.lean` adjusted row `1023` for `D` and was unwired; `PrivateDraws` used noncomputable `leftInverse`. | One master draw + 79 causal cached-oracle queries give `(56 + 80(a+1))/2^256` for all 80 words and 24 tree seeds with no nonce-injectivity premise; `correctionRow 2 = 0` and explicit `Projection` wired into `PrivateDraws`/`Privacy`/`Joint`. | **Genuine closure of master-draw seed law (no nonce injectivity) and row-0 `D` balancing; F8 remains open end-to-end.** `cachedStopped`/`seedComparison` ignore the 24 tree seeds; `0x7e`/`0x7f` and 525,144 non-tree byte keys remain unencoded; `seedComparison` is separate from `paymentContext`. |
| **Campaign privacy & `Context`** (`P8/Offset`, `Batch`, `Affine`, `Coefficients`, `MaskResponse`, `Computation`, `Observer`, `Allocation`, `Context`, `Crossings`) | All 19 `Context.proof` arguments open; crossings evaluated only in Python. | `offsetLaw`, `maskResponse`, `messageLaw`, `paymentDirections`, `observeLaw`, `allocation`, `paymentContext`, `exactFormula`, and `crossings` (`n = 7` vs `8` at `q = 2^96`, `n = 61,680` vs `61,681` at `q = 0`) proved in Lean. | **Genuine closure of algebraic `offset`/`Directions`, observer law, cardinality split, and exact crossings; `Context` remains uninstantiated for V2.** `pg`, query-aligned `alloc`, `Wiring`, `Family`, `session`, and simultaneous adaptive `Campaign.many` instantiation remain open. |
| **F9: publication & rank compression** (`P8/Coordinates`, `Compression`, `RankBounds`, `Upper`, `Publication`) | Required `319 × 319` mask minor, upper bound `320`, spare `≥ 509`, and joint `≤ 510` directly; no `Predict` on `Trial.Pool`. | `spareLower` (`2h + d ≤ finrank(spare)`), `jointUpper` (`rank(joint) ≤ 2u + 92`), `rankInterval`, `predictWords` (22 digest words), and `fromRanks` proved. | **Genuine algebraic simplification; all concrete V2 ranks and screens remain conditional.** Ranks `119`, `209`, `91` (or `319`), `unrestricted ≤ 209` (45 row equations), all four screens/chains, remaining `Predict` laws, and `node` remain open. |
| **F6 & ArkLib BCH+25** | F6 metering/computability open; `BCH25_Theorem_4_6` discharged in Lean 4.36 only. | Unchanged in Pass 8. | **Unchanged; all Pass 7 F6 and toolchain-split gaps remain open.** |

### 6.2 Joint satisfiability probes (`Referee/P8Probe.lean`)

To verify that every new Pass 8 structure and hypothesis is jointly satisfiable and non-degenerate over `(M, F, G)`, `probeGeometry`, `probeCodes`, and concrete `Trial.Pool`/`History` instances, I wrote 11 probes in [docs/v2-128/lean/Referee/P8Probe.lean](lean/Referee/P8Probe.lean):

- `f5_atPoint_nonzero_nonbool_probe` (`L144-L214`): nonzero opening off-cube Poseidon check (`799,527,518`).
- `f5_partial_sums_and_interactive_probe` (`L219-L236`): joint `Payment.individual`, `Payment.registration`, and `Payment.interactive`.
- `f5_readerGap_obstruction_probe` (`L241-L260`): concrete `Strict.unchanged` and `Strict.incompatible`.
- `f8_master_derivation_and_treeLaw_probe` (`L276-L295`): length-3 history `Derivation.treeLaw` (`376 / 2^256`, no nonce injectivity), `saltInput`, and `differentDomain`.
- `f8_balance_row0_and_projection_probe` (`L299-L305`): `correctionRow` (`1023, 1023, 0`) and `trialProjection`.
- `f8_cachedStopped_and_seedComparison_probe` (`L319-L335`): joint `Campaign.seedComparison` on `p8ConstFamily` and `p8Hist3`.
- `campaign_offset_and_paymentDirections_probe` (`L359-L375`): joint `Concrete.offsetLaw`, `Payment.maskResponse`, and `Trial.paymentDirections`.
- `campaign_paymentContext_and_allocation_probe` (`L379-L414`): joint `Observer.allocation`, `Observer.canAllocate`, and `Campaign.paymentContext` with explicit `Program`, `alloc`, and `Wiring`.
- `campaign_crossings_and_exactFormula_probe` (`L417-L427`): `fieldSize`, `ceiling`, `remainder`, and all four `Campaign.crossings` bounds.
- `f9_rank_compression_and_interval_probe` (`L435-L451`): `extension`, `spareLower`, `jointUpper`, and `rankInterval` on `p8BasisPoints`.
- `f9_predictWords_and_fromRanks_probe` (`L457-L473`): `Trial.predictWords` (4 of 22 coordinates) and `Trial.fromRanks`.

All 11 probes compiled with exit `0`, zero warnings, zero swaps, and strictly `[propext, Classical.choice, Quot.sound]`.

---

## 7. Independent compile receipts

I compiled all 206 dependency targets from `docs/v2-128/lean/P8-receipts.tsv` in dependency order into a fresh `.olean` cache, followed by `docs/v2-128/lean/Referee/P8Probe.lean`, one file at a time under Lean 4.32.0 from `AspisFormal` using `/usr/bin/time -l lake env lean -M6144 -j1 --root=<lean-dir> -o <cache>/<mod>.olean <abs-file>` at base commit `5b98b7c2586` (Pass 8 merge on `v2-128-lean-ref6`). Every target exited `0` with `0` swaps and standard axioms only (no `sorryAx` or custom axioms).

- **All 206 Pass 8 dependency targets:** `206/206` exit `0`, `0` swaps, sum of wall times `580.87 s`, highest peak RSS `3,890,053,120` bytes (`3.62 GiB`).
- **All 40 new `P8/*.lean` targets:** `40/40` exit `0`, `0` swaps, sum of wall times `114.52 s`, highest peak RSS `3,156,623,360` bytes (`2.94 GiB`).

Selected key targets from this independent run:

| Target | Exit | Wall (s) | Peak RSS (bytes) | Swaps | `#print axioms` |
|---|---:|---:|---:|---:|---|
| `docs/v2-128/lean/P8/Poseidon.lean` | `0` | `3.57` | `3,025,338,368` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P8/Agreement.lean` | `0` | `2.73` | `3,025,420,288` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P8/Partial.lean` | `0` | `2.80` | `3,084,124,160` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P8/Strategy.lean` | `0` | `2.54` | `3,018,670,080` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P8/Interactive.lean` | `0` | `2.29` | `3,006,152,704` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P8/ReaderGap.lean` | `0` | `2.44` | `3,021,209,600` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P8/Derivation.lean` | `0` | `2.80` | `3,036,643,328` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P8/SeedLaw.lean` | `0` | `2.43` | `3,026,354,176` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P8/TreeInputs.lean` | `0` | `2.54` | `3,031,941,120` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P8/SeedPrivacy.lean` | `0` | `2.49` | `3,028,418,560` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P8/Computation.lean` | `0` | `2.92` | `3,058,024,448` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P8/Context.lean` | `0` | `3.11` | `3,059,515,392` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P8/Crossings.lean` | `0` | `2.45` | `3,031,646,208` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P8/RankBounds.lean` | `0` | `3.60` | `3,048,030,208` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P8/Upper.lean` | `0` | `3.13` | `3,039,903,744` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P8/Publication.lean` | `0` | `2.88` | `3,055,943,680` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P8/Audit.lean` | `0` | `2.65` | `2,987,278,336` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/Referee/P7Probe.lean` | `0` | `3.54` | `3,088,072,704` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/Referee/P8Probe.lean` | `0` | `3.36` | `3,103,703,040` | `0` | `Classical.choice, Quot.sound, propext` |

---

## 8. Classified findings and verdict

### 8.1 Findings summary

| ID | Classification | Scope | Citation | Finding |
|---|---|---|---|---|
| P8-F5a | **NOT AN ISSUE** | F5 (`atPoint` off-cube Poseidon fix) | `P8/Poseidon.lean:10-75`, `P8/Agreement.lean:15-77`, `P7/Air.lean:40-48`, `P8/Boolean.lean:83-90`, `P8/RowIdentity.lean:64-84`, `P8/RoundDegree.lean:100-135`, `f5w24_statement.py:1918-2229`, `Referee/P8Probe.lean:144-214` | `Payment.atPoint` matches V2's `evaluate_poseidon24_quad_f` at arbitrary `F^10` points (20/20 random points and openings verified in exact arithmetic; nonzero opening `799,527,518` proved in Lean); Boolean-row identity and degree bounds `26`/`27` are re-derived on the corrected definition. |
| P8-F5b | **NOT AN ISSUE** | F5 (interactive partial sums and adaptive registration) | `P8/Partial.lean:16-119`, `P8/Opening.lean:103-107`, `P8/Total.lean:56-63`, `P8/Adaptive.lean:15-92`, `P8/Strategy.lean:13-43`, `P8/Interactive.lean:10-16`, `Referee/P8Probe.lean:219-236` | `SemanticTests.partialSums` and adaptive `Tables` registration are genuinely discharged in the interactive IOP model (`Payment.interactive`, `≤ R < 2^-133` given `D`, `C₀`, and `bch`). |
| P8-F5c | **NOT AN ISSUE** (real V2 wire) / **CONFIRMED** (Lean byte-oracle registration) | F5 (`ReaderGap.lean` vs V2 wire format and `Strict.paymentBound`) | `P8/ReaderGap.lean:23-41`, `P5/Reader.lean:41-61`, `P5/Recovery.lean:48-58`, `P7/Transfer.lean:82-100`, `bincu_gaff.py:1036-1188, 1270-1275, 1629, 1739`, `PROOF128.md:75-95, 129` | `ReaderGap` is purely a Lean `Auxiliary`/`Decoded` interface obstruction, not a malleability defect in V2's wire format (V2 absorbs every sent polynomial before squeezing and reconstructs omitted coefficients uniquely). Byte-oracle `registration` in `Strict.paymentBound`, sequential byte parsing, Poseidon2/Merkle spend semantics, concrete `Geometry`/`Codes D`, Lean 4.32/4.36 BCH+25 unification, and `J(2^128) > 1` remain open. |
| P8-F8a | **NOT AN ISSUE** | F8 (master-draw tree seeds without nonce injectivity; row-0 `D` balance) | `P8/Derivation.lean:8-95`, `P8/Pin.lean:10-95`, `P8/SeedLaw.lean:75-87`, `P8/TreeInputs.lean:25-84`, `P7/Balance.lean:29-42`, `P6/Attempts.lean:29-48`, `P7/Sampling.lean:15-23`, `Referee/P8Probe.lean:276-305` | All 24 tree seeds are derived from one master draw in the cached oracle with comparison bound `(56 + 80(a+1)) / 2^256` and no nonce-injectivity assumption; row-0 `D` and row-1023 `H` balancing via explicit `Projection` replaces `leftInverse` across `PrivateDraws`, `Privacy`, and `Joint`. |
| P8-F8b | **CONFIRMED** | F8 (unused tree seeds in `cachedStopped`, missing `0x7e`/`0x7f` and 525,144 non-tree keys, disconnected `seedComparison`) | `P8/SeedSchedule.lean:67-112`, `P8/SeedPrivacy.lean:22-36`, `P8/Context.lean:56-70`, `f5h_privacy.py:375-386` | `PrivateDraws.seeded` reads only the three zero-check digests and draws expanders and `Trial.Pool` independently without using the 24 tree seeds; `Derivation.lean` omits `0x7e`/`0x7f` (`private_trace_seed`, `private_col_seed`); the 525,144 non-tree sites lack byte encodings and domain-separation proofs; `seedComparison` is separate from `paymentContext`. |
| P8-CAMPa | **NOT AN ISSUE** | Campaign privacy (algebraic `offset`/`Directions`, observer law, cardinality split, exact crossings) | `P8/Offset.lean:47-106`, `P8/Batch.lean:20-51`, `P8/Affine.lean:36-55`, `P8/MaskResponse.lean:53-75`, `P8/Computation.lean:45-88`, `P8/Observer.lean:30-88`, `P8/Allocation.lean:21-35`, `P8/Crossings.lean:9-41`, `Referee/P8Probe.lean:359-427` | `offsetLaw`, `paymentDirections`, `observeLaw`, `allocation`, `exactFormula`, and all four `crossings` (`128.192458` at `n = 7` vs `127.999813` at `n = 8` for `q = 2^96`; `128.000022` at `n = 61,680` vs `127.999999` at `n = 61,681` for `q = 0`) are proved and recomputed exactly. |
| P8-CAMPb | **CONFIRMED** | Campaign privacy (uninstantiated `Context` execution obligations and bilinear `n = 8` crossing) | `P8/Context.lean:18-61`, `P8/Allocation.lean:32-35`, `P7/Contexts.lean:42-48`, `P8/Crossings.lean:35-41` | `paymentContext` leaves `pg` (full 151,520,064-site causal byte program), query-order-consistent `alloc`, `Wiring`, transcript-realised `Family`, `encode`/`error`/`failure`/`session`, concrete `e`/`node`/`D`, and simultaneous adaptive `Campaign.many` instantiation open; the proved upper bound crosses below 128 bits at `n = 8` (`q = 2^96`) and `n = 61,681` (`q = 0`). |
| P8-F9a | **NOT AN ISSUE** | F9 (rank compression inequalities, `predictWords`, `fromRanks`) | `P8/Coordinates.lean:12-55`, `P8/Compression.lean:24-86`, `P8/RankBounds.lean:80-86`, `P8/Upper.lean:27-45`, `P8/Publication.lean:14-99`, `Referee/P8Probe.lean:435-473` | `spareLower` (`2h + d ≤ finrank(spare)`), `jointUpper` (`rank(joint) ≤ 2u + 92`), `rankInterval`, `predictWords`, and conditional `fromRanks` are genuinely proved and jointly satisfiable. |
| P8-F9b | **CONFIRMED** | F9 (unproved concrete ranks, unrestricted upper bound, screens, chains, and `Predict`) | `P8/Publication.lean:23-47`, `P8/RankBounds.lean:10`, `P8/Upper.lean:38-45`, `P6/Minors.lean:40-71`, `P6/MaskMinor.lean:29-51` | Concrete ranks `119` (`traceMatrix`), `209` (`helperMatrix`), `91` (`maskW`, replacing `319` on `maskMatrix`), and `unrestricted ≤ 209` (45 row-dependence equations), together with all four screens, chains, cleared polynomial matrices, determinant witnesses, remaining `Predict` laws, and concrete `node : Line₁ → M`, remain unproved. |
| P8-F6 | **CONFIRMED** | F6 (extraction cost unchanged) | `P6/Run.lean:39-48`, `P6/Data.lean:27-38`, `P6/Win.lean:5-19, 69-79` | Pass 8 made no changes to F6; single-unit arithmetic metering, linear-time Merkle trie, computable extractor assembly, and byte-oracle wiring remain open. |

### 8.2 Verdict

**Now proved (kernel-checked in Lean 4.32.0 under `[propext, Classical.choice, Quot.sound]`):**

1. **Corrected off-cube Poseidon AIR and interactive extraction (`P8/Poseidon`..`Interactive`, `P7/Air`):** Nonlinear selector-mixed `Payment.atPoint` matching V2's `evaluate_poseidon24_quad_f` at all field points, Boolean-row preservation, individual degree bound `27`, 10-round causal partial-sum chains, adaptive `Tables` registration (`Payment.registration`), and interactive extraction `Payment.interactive` (`≤ R < 2^-133` given `D`, `C₀`, and `bch`).
2. **Master-draw seed derivation and explicit balance projection (`P8/Derivation`..`SeedPrivacy`, `P7/Balance`, `P6/Attempts`, `P7/Sampling`):** Derivation of all 80 attempt/seed words and 24 tree seeds from one 256-bit master draw in the cached oracle at distance `(56 + 80(a+1)) / 2^256` with no nonce-injectivity assumption, domain separation from the 150,994,920 Merkle tree sites, row-0 `D` and row-1023 `H` balancing wired without `leftInverse`, and the stopped-observation bound `cachedStopped` / `seedComparison`.
3. **Algebraic privacy directions, observer law, and exact campaign crossings (`P8/Offset`..`Crossings`):** `Concrete.offsetLaw`, `Payment.maskResponse`, `Trial.messageLaw`, `Trial.paymentDirections`, `Observer.law`, `Observer.allocation`, `Campaign.paymentContext`, `Campaign.exactFormula`, and Lean-checked 128-bit crossings (`n = 7` vs `8` at `q = 2^96`; `n = 61,680` vs `61,681` at `q = 0`).
4. **Rank compression and conditional publication (`P8/Coordinates`..`Publication`):** `2h + d ≤ finrank(spare)`, `rank(joint) ≤ 2u + 92`, `rankInterval`, `predictWords` on the 22 digest words, and conditional `Trial.fromRanks`.

**Still remaining before >128-bit classical security for Aspis V2 is established:**

1. **F5 (byte-oracle soundness):** Replace `readPrefix`/`Auxiliary` with a concrete sequential 65,372-byte prefix parser and prove byte-oracle `registration` for `Strict.paymentBound`; prove Poseidon2 commitment, nullifier, Merkle-membership, and append spend semantics; construct concrete `Geometry` and `Codes D`; unify the Lean 4.36 ArkLib BCH+25 discharge with the Lean 4.32 chain; and account for SHA-256 collision margin (`J(2^128) > 1`) and Poseidon2 assumptions.
2. **F8 and campaign privacy:** Add `0x7e`/`0x7f` seed derivations and byte encodings with domain separation for all 525,144 non-tree sites; connect the 24 derived tree seeds into the actual expander and Merkle tree program; build the full 151,520,064-site causal byte `Program`, query-aligned `alloc`, transcript-realised `Family`, and `Wiring` proof; instantiate `Campaign.many` simultaneously across adaptive histories and real continuations; and account for multi-proof bilinear loss (`n ≥ 8` at `q = 2^96`).
3. **F9 (publication):** Certify concrete ranks `119` (`traceMatrix`), `209` (`helperMatrix`), `91` (`maskW`), and `unrestricted ≤ 209` (45 row-dependence identities), construct the cleared polynomial matrices and four determinant witnesses, prove the remaining `Predict` laws on `Trial.Pool`, instantiate `node : Line₁ → M`, and discharge all four screens, chains, and `cert` in `fromRanks`.
4. **F6 (extraction cost):** Meter all callback field arithmetic in a single base-field unit, replace the `O(N · Q)` Merkle scan with a linear-time trie, make extractor assembly computable, and wire it into `Strict.paymentBound`.
5. **Source-to-model refinement:** Connect the compiled Rust verifier and pool settlement path (within 1,300,000 CU in one Solana transaction) to the formal soundness and privacy models.
