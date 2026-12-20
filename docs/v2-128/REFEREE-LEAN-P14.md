# Independent Referee Audit of Lean Pass 14 (Campaign Privacy)

**Verdict: REJECT Pass 14 headline claims as stated (vacuous due to an unsatisfiable witness predicate).**

**Target not yet established.** Neither the 128-bit campaign privacy target over `n = k = p = 2^20`, `q = 2^96` nor the overall objective of more than 128 bits of classical security without grinding is established by Pass 14. The headline theorems `campaignPrivacy`, `ownerPrivacy`, `ownerPrivacy130`, and `ownerPrivacyMaxN` are proved from standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), and the underlying frontier hybrid, `swapCoins` coupling, adaptive bad-event bounds, and exact rational arithmetic are mathematically sound. However, the witness predicate `ValidPayment` (`docs/v2-128/lean/P14/Causal.lean:34`) is unconditionally unsatisfiable because `Concrete.col` (`docs/v2-128/lean/P6/Free.lean:42`) maps free-cell coordinates to the leading columns `0 .. width - 1` rather than the trailing columns `27 - width .. 26` implemented by `is_free_base_cell_24` (`docs/v2-128/f5h_privacy.py:34-58`). Consequently, `RealWitnesses` (`docs/v2-128/lean/P14/Inject.lean:87`) is empty whenever the payment index type `I` is nonempty, and the premises of `ownerPrivacy`, `ownerPrivacy130`, and `campaignPrivacy` (for every `n >= 1`) imply `False`. We machine-checked this refutation in `docs/v2-128/lean/Referee/P14Probe.lean` (`p14_validPayment_unsat`, `p14_realWitnesses_unsat`, `p14_ownerPrivacy_premises_imply_false`, and `p14_campaignPrivacy_pos_n_vacuous`).

Missing obligations before the privacy target can be claimed as established:

1. Repair `Concrete.col` in `docs/v2-128/lean/P6/Free.lean:42` to `27 - width x.1.1 x.1.2 + x.2.val` so that `Concrete.freeMap` operates on the trailing free columns, update the affected witness lemmas (such as `freeMapNonzero` in `docs/v2-128/lean/P14/Instance.lean:280`), and recompile the affected closure.
2. Exhibit and machine-check at least one concrete nontrivial payment witness satisfying `RealWitnesses` (both `IsRealMasked` and `ValidPayment`) inside Lean so that non-vacuity is permanently verified.
3. Close or formally bound the model-to-prover departures enumerated in Section (e), including the prover error taxonomy, the non-durable per-attempt nonce store, the absence of a refinement proof linking the pinned V2-PIN-1 prover (`AspisV2Prover/Funs.lean`, SHA-256 `4dced9af`) to `Wire.real`, and the unverified soundness and end-to-end verifier obligations outside Pass 14.

## Summary of Findings

| ID | Area | Status | Location | Summary |
|---|---|---|---|---|
| F1 | (b) Satisfiability / (e) Model | **CONFIRMED** | `docs/v2-128/lean/P6/Free.lean:42`, `P14/Causal.lean:34`, `P14/Inject.lean:87`, `f5h_privacy.py:34-58` | `Concrete.col` places free noise on columns `0 .. width - 1` instead of `27 - width .. 26`. Adding a single unit free coordinate perturbs logical row 0, column 0, shifting `Payment.rows` at lane 7 by `1 : F` for every input, witness, and active mask. Therefore `ValidPayment` and `RealWitnesses` (for nonempty `I`) are uninhabited, making `ownerPrivacy`, `ownerPrivacy130`, and `campaignPrivacy` (`n >= 1`) vacuous. |
| F2 | (e) Model vs Prover | **CONFIRMED** (departure) / **PLAUSIBLE** (side channel) | `f5w24_prover.rs:461,1644-1650,1677-1685,1751,1822,1855-1859,1872` vs `docs/v2-128/lean/P12/Wire.lean:98-103` | The prover exposes a richer error set (`Entropy`, `Semantic`, `Query`, `Merkle`, `Allocation`, `AttemptsExhausted`), draws `master_seed` via `getrandom::fill`, retries on `Error::Rejected` (including `sample_ood_f_simul` failures) while aborting immediately on `Error::Semantic` (including 2-try `absorb_sample` rejection), and returns `(proof, ranks, attempt)` in `prove_f5w24_with_ranks`. Any caller exposing internal error variants, `ranks`, or wall-clock retry counts exceeds the modelled `Result` interface. |
| F3 | (e) Model vs Prover | **CONFIRMED** (departure) / **NOT AN ISSUE** (ROM) | `docs/v2-128/f5h_privacy.py:70-80` vs `docs/v2-128/lean/P11/Draw.lean:15-21`, `P9/Expanders.lean:18-35` | The prover runs an unbounded rejection loop over `TRACE-NOISE` hash blocks (`counter += 1`), while `Wire.real` fixes a two-block window and aborts with `failedSeed` on double rejection (probability roughly `2^-496` per slot). Negligible for ROM indistinguishability, though it alters exact query counts and timing on `2^31 - 1` hits. |
| F4 | (e) Model vs Prover | **CONFIRMED** (departure) / **NOT AN ISSUE** (ROM) | `f5w24_prover.rs:1849-1860`, `AspisV2Prover/Funs.lean:39947-40033` vs `docs/v2-128/lean/P11/Draw.lean:39-41`, `P11/Online.lean:19-31` | `Wire.real` derives private coins for all 8 attempts eagerly (charging `151,520,064` internal hashes per payment), whereas the pinned prover derives attempt `a` lazily only when earlier attempts returned `Err(Error::Rejected)`. Eager derivation is conservative in the ROM; wall-clock timing proportional to attempt count lies outside `Client`. |
| F5 | (e) Model vs Prover | **PLAUSIBLE** (operational hazard) | `f5w24_prover.rs:1513` | `prove_f5w24_attempt` instantiates a fresh `InMemoryStateOnlyMaskNonceStore::default()` on every attempt despite its comment claiming durable nonce reservation. This matches `Wire.real` only if the platform CSPRNG never repeats a `master_seed`; it provides no defence against caller seed reuse. |
| F6 | (a) Statement & Simulator | **NOT AN ISSUE** | `docs/v2-128/lean/P12/Interface.lean:47-53`, `P12/Bound.lean:15-20`, `P12/Owner.lean:53`, `P14/Attempted.lean:41` | `Wire.interact` is syntactically and semantically witness-independent, taking only `(e, family, t, h)`. `Client I V n r` is a genuine adaptive decision tree over `n` payments and `r` shared-oracle queries, and `Close` quantifies over all randomised distinguishers `V -> PMF Bool`. |
| F7 | (c) Deep-leaf & `swapCoins` | **NOT AN ISSUE** (coupling soundness) | `docs/v2-128/lean/P14/Frontier.lean:609-685`, `P14/Hybrid.lean:1801-1895`, `P14/Inject.lean:26-81`, `P14/ReplayDeep.lean:82` | `swapCoins_inj` proves injectivity on `GoodIdeal`, and `extendInjection` extends any subset injection on a finite type to an `Equiv.Perm` agreeing on `GoodIdeal`. Height-1 absorption of pre-payment deep-leaf hits is sound under `¬(B4a ∨ B4b ∨ B4d)` because the sibling leaf digest is undisclosed and uniformly random. Concrete invocation still inherits F1 via `RealWitnesses`. |
| F8 | (d) Bad events & Numerics | **NOT AN ISSUE** | `docs/v2-128/lean/P14/Measure.lean:139-214,1339-2459`, `P14/Owner.lean:334-363` | Every bad-event bound `prob_B1` through `prob_B4e` is proved for adaptive queries via `chance_guess1_adapt` and `chance_guess2_adapt`. Independent exact rational arithmetic (`fractions.Fraction`) confirms every term, `campaignBound = 6.209003839650002e-40` (`130.242762` bits), and the sharp maximum `n = 4,962,934`. |

---

## (a) Statement, Adaptivity, and Witness-Independence

All headline statements in `docs/v2-128/lean/P14/Measure.lean` and `docs/v2-128/lean/P14/Owner.lean` were checked by compiling both `P14.Audit` (matching `docs/v2-128/lean/P14-statements.txt` with zero diff across all 453 printed declarations) and `docs/v2-128/lean/Referee/P14Probe.lean`. Every headline theorem depends strictly on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero custom axioms, and zero `native_decide` across the entire `docs/v2-128/lean/P14/` directory.

### Exact Headline Statements

In namespace `V2.ZK.Campaign.Seeded.Online.Wire.Joint`, the four headline theorems are:

- `campaignPrivacy` (`docs/v2-128/lean/P14/Measure.lean:2447-2459`):
  ```lean
  ∀ {I V : Type} {n r : ℕ} (e : Fin orderF ≃ F) (family : I → PublicPayment)
    (w : (i : I) → Online.Witness (statement (family i))) (actOf : I → ActiveFn)
    (t : Client I V n r) (q k p : ℕ),
    r ≤ q + 1369 * k + 2 ^ 28 * p →
    RealWitnesses e family w actOf →
    Close (Wire.real e family w t) (interact e family t start) (Joint.campaignBound n q k p)
  ```
- `ownerPrivacy` (`docs/v2-128/lean/P14/Owner.lean:344-351`): specialises `campaignPrivacy` to `n = 2 ^ 20`, `q = 2 ^ 96`, `k = 2 ^ 20`, `p = 2 ^ 20`, and replaces `campaignBound` by `dy 128` (`1 / 2 ^ 128`).
- `ownerPrivacy130` (`docs/v2-128/lean/P14/Owner.lean:334-341`): same specialisation with upper bound `dy 130` (`1 / 2 ^ 130`).
- `ownerPrivacyMaxN` (`docs/v2-128/lean/P14/Owner.lean:355-363`): quantifies over `n ≤ 4962934` and `r ≤ 2 ^ 96 + 1369 * n + 2 ^ 28 * n`, bounding `Close` by `dy 128`.

### Unfolded Definitions

1. **`Close`** (`docs/v2-128/lean/ZK/Retry.lean:14`): given two discrete distributions `p q : PMF V` and `ε : ℝ`, `Close p q ε` asserts that for every randomised test `f : V → PMF Bool`, `|(p.bind f) true - (q.bind f) true| ≤ ε`. For discrete `V`, this equals the total variation distance between `p` and `q`.
2. **`Client I V n r`** (`docs/v2-128/lean/P12/Bound.lean:15-18`): an inductive decision tree indexed by the remaining payment budget `n` and shared-oracle query budget `r`, with three constructors:
   - `done : PMF V → Client I V 0 0` (randomised final output),
   - `ask : Bytes → (Digest → Client I V n r) → Client I V n (r + 1)` (arbitrary byte-string oracle query whose continuation receives the 256-bit `Digest`),
   - `pay : I → (Result → Client I V n r) → Client I V (n + 1) r` (payment request on an adaptively chosen index `i : I` whose continuation receives `Result`).
3. **`Result`** (`docs/v2-128/lean/P12/Wire.lean:98-103`): has four constructors, `failedSeed`, `failedScan`, `exhausted`, and `proof (attempt : Fin 8) (bytes : Bytes)`. Here `bytes` is the exact serialised wire proof (commitments, FRI foldings, openings, Merkle authentication paths, and query transcript) produced by `publish` on the first passing retry attempt `attempt : Fin 8`.
4. **`Wire.real`** (`docs/v2-128/lean/P12/Owner.lean:53`): compiles the `Client` tree via `P12/Owner.lean` and `P11/Online.lean` into a game over a single shared random oracle initialised on the finite domain `domain e family w t` (the union of all inputs queried by the tree and all private derivation slots for the payment family), drawing an independent 256-bit `master_seed` per payment, running all 8 retry attempts against the witness `w i`, and returning the first passing proof or the corresponding abort code.
5. **`Wire.interact`** (`docs/v2-128/lean/P12/Interface.lean:47-53`): executes `Client` against a lazy shared-oracle table `Store` (`Bytes → Option Digest`) starting from `start = fun _ => none`. On `ask x k`, it returns the cached digest if `h x = some d`, and otherwise samples `d` uniformly from `Digest` and stores `h[x ↦ d]`. On `pay i k`, it invokes the simulator `simulate e (family i)` using only the public statement `family i`, with no access to `w`, `actOf`, or any witness-derived closure, and updates `h` only with the public transcript hashes emitted by the simulated proof.
6. **`observe8`** (`docs/v2-128/lean/P14/Attempted.lean:41-55`): evaluates an 8-attempt bundle `c : Fin 8 → Computation d air` against a valid trace `v` by checking whether each attempt passes the rank/scan guard and then returning the winning attempt index and its observable proof components (or the failure status) together with the accumulated rejection-reason list across prior failed attempts.
7. **`RealWitnesses`**, **`IsRealMasked`**, and **`ValidPayment`** (`docs/v2-128/lean/P14/Inject.lean:87`, `P14/Instance.lean:53`, `P14/Causal.lean:34`): `RealWitnesses e family w actOf` requires that for every `i : I`, the witness `w i` satisfies both `IsRealMasked e (inputs (family i)) (w i).1 (actOf i) (w i).2` (the arithmetic closure `(w i).2` equals the canonical masked arithmetic produced from the base trace `(w i).1`, free mask `x`, and active mask `actOf i`) and `ValidPayment (inputs (family i)) (w i).1 (actOf i)` (for every free-mask vector `x : V M 8250`, active-mask vector `act : V F 414`, and verifier challenge `z`, adding `Concrete.freeMap x` to `(w i).1` preserves every constraint row of `Payment.rows`).
8. **`campaignBound`** and **`badBound`** (`docs/v2-128/lean/P14/Measure.lean:2370-2445`): `campaignBound n q k p = min 1 (n * (Secret.cost internal 200 (Strict.limit n q k p) radix + Strict.loss) + badBound n (q + 1369 * k + 2 ^ 28 * p))`, where `badBound` sums the eight explicit adaptive bad-event fractions `B1` through `B4e`.

### Assessment of Adaptivity and Witness-Independence (`F6: NOT AN ISSUE`)

Within the modelled wire interface, both properties hold cleanly:

- **Witness-independence of `Wire.interact`:** `Wire.interact` does not take `w` or `actOf` as parameters and contains no witness-dependent closures. We proved `p14_interact_witness_independent_probe` (`docs/v2-128/lean/Referee/P14Probe.lean:250-258`), confirming that `Wire.interact e family t start` is definitionally identical for any two witness families `w₁, w₂` and active maps `act₁, act₂`.
- **Adaptivity of `Client`:** Every `ask` and `pay` node branches arbitrarily on the full prior history (all prior oracle responses, commitments, openings, winning retry attempt index `Fin 8`, and abort codes). We proved `p14_adaptive_client_probe` (`docs/v2-128/lean/Referee/P14Probe.lean:283-286`) exhibiting an adaptive client that queries the oracle, branches on the digest, requests a payment, and branches on the proof bytes and attempt index to choose a second oracle query. Two minor interface restrictions are worth noting for completeness: `Client I V n r` fixes exact budgets `(n, r)` along every root-to-leaf path (which can be padded by dummy `ask`/`pay` steps when `I` is nonempty), and `Result` omits wall-clock timing, per-attempt rejection reasons of failed retries, and internal rank vectors (discussed under Section (e)).

---

## (b) Satisfiability of `RealWitnesses` (`F1: CONFIRMED`, Critical)

We attempted to construct a concrete nontrivial payment satisfying `RealWitnesses` in Lean and found that **`ValidPayment` (`docs/v2-128/lean/P14/Causal.lean:34`) is unconditionally false for every input, every base trace, and every active-mask function.**

### Root Cause in `docs/v2-128/lean/P6/Free.lean:42`

The masked base trace adds `Concrete.freeMap x` (`docs/v2-128/lean/P6/Noise.lean:26`) to the witness base trace `t : IOP.Witness M` (27 base columns by 1024 logical rows). Each coordinate `u : Concrete.Free` specifies a block `b : Fin 64`, an intra-block row `i : Fin 16`, and a local free-column offset `j : Fin (width b i)`. In the Rust prover overlay (`is_free_base_cell_24`, `docs/v2-128/f5h_privacy.py:34-58`), a row with `width` free cells places those free cells in the **trailing** columns `27 - width .. 26`:

- Poseidon rows (blocks `0..31` and row 0 of block 32; 513 rows, `width = 3`): columns `24, 25, 26` (the 24-element Poseidon state occupies columns `0..23`).
- Merkle path rows (block 32 rows `1..15`, blocks `33..34`, block 35 row 0; 48 rows, `width = 16` or `7`): columns `11..26` or `20..26`.
- Block-63 state rows (13 rows with `width < 27`): columns `27 - width .. 26`.
- Completely unused rows (`width = 27`): all columns `0..26`.

In Lean, however, `Concrete.col` (`docs/v2-128/lean/P6/Free.lean:42`) is defined as:

```lean
def col (x : Free) : Fin 27 := ⟨x.2.val, x.2.isLt.trans_le (widthCap _ _)⟩
```

This maps the `width` free coordinates to the **leading** columns `0 .. width - 1`. An independent Python check over all `1024 × 27` cells confirms that `Concrete.col` places free noise onto active Poseidon state columns `0..2` on all 513 Poseidon rows, onto constrained Merkle columns on all 48 Merkle rows, onto constrained block-63 columns on 13 rows, and onto 832 endpoints of the 133 copy-argument edges. Changing `col` to `27 - width x.1.1 x.1.2 + x.2.val` reduces overlaps with all 31 AIR lanes and all 133 copy edges to zero (all 133 copy edges also lie on active rows, with zero endpoints on inactive rows).

### Machine-Checked Refutation in `Referee/P14Probe.lean`

In `docs/v2-128/lean/Referee/P14Probe.lean`, we chose the single free coordinate `badFreeCoord : Concrete.Free := ⟨(0, 0), ⟨0, by decide⟩⟩` (block 0, row 0, local offset 0), which has `col = 0`, `coeff = 0`, and `inactive 0 = true`, and formed the unit noise vector `badMaskVec := Pi.single (Concrete.source badFreeCoord) 1`. We proved:

1. `p14_freeMap_corrupts_row0_col0` (`P14Probe.lean:96-163`): `Concrete.freeMap badMaskVec` evaluates to `1 : M` at logical row 0 (`row0 = Concrete.number.symm 0`), column 0, and to `0 : M` at `(row0, 1)`, `(row0, 2)`, and `(row0, 3)`.
2. `p14_rows_diff_one` (`P14Probe.lean:166-188`): at `(row0, lane 7)`, `Payment.rows` evaluates `pack (initial s 0 z) 0 = z 0 + α z 1 + α^2 z 2 + α^3 z 3` (since `row0` is the first Poseidon permutation row, where lane 7 checks the first four state words against the initial-state boundary). Adding `badMaskVec` shifts `Payment.rows` at `(row0, 7)` by `1 : F` for every statement `s`, challenge `z`, witness `t`, and active vectors `act₁, act₂`.
3. `p14_validPayment_unsat` (`P14Probe.lean:191-199`): `ValidPayment a t actOf` requires `Payment.rows` at `(row0, 7)` to be `0` at both `x = 0` and `x = badMaskVec`, forcing `(1 : F) = 0`, contradiction. Hence `∀ a t actOf, ¬ ValidPayment a t actOf`.
4. `p14_realWitnesses_unsat` (`P14Probe.lean:202-207`): for any `[Nonempty I]`, `∀ e family w actOf, ¬ RealWitnesses e family w actOf`.
5. `p14_ownerPrivacy_premises_imply_false` (`P14Probe.lean:217-222`) and `p14_campaignPrivacy_pos_n_vacuous` (`P14Probe.lean:225-233`): because any `Client I V (n + 1) r` yields `Nonempty I` (`p14_client_inhabits_index`, `P14Probe.lean:211-214`), the exact hypotheses of `ownerPrivacy`, `ownerPrivacy130`, `ownerPrivacyMaxN` (`n >= 1`), and `campaignPrivacy` (`n >= 1`) imply `False`.

### Secondary Observations on `IsRealMasked` and Pass 14's Self-Tests

- **`IsRealMasked` is satisfiable on its own and non-circular:** we proved `p14_isRealMasked_satisfiable_alone` (`P14Probe.lean:237-246`), showing that for every `e`, `a`, `t`, and `actOf`, there exists an `Arithmetic` closure satisfying `IsRealMasked e a t actOf`. `RealWitnesses` does not assume witness-independence; the vacuity comes strictly from the `ValidPayment` conjunct colliding with `P6/Free.lean:42`.
- **Pass 14's negative probes were partially masked by the vacuity:** `P14/Instance.lean:280` (`freeMapNonzero`) relied on the same broken coordinate `⟨(0, 0), 0⟩` at column 0. Furthermore, `realWitnesses_rejects_leak` and `realWitnesses_rejects_bodyLeak` (`P14/Owner.lean:367-387`) hold trivially whenever `RealWitnesses` is empty, although the underlying lemmas `leakProbe_fails` and `bodyLeakProbe_fails` do independently refute `IsRealMasked` without invoking `ValidPayment`.
- **Repair feasibility:** Replacing `P6/Free.lean:42` with `⟨27 - width x.1.1 x.1.2 + x.2.val, ...⟩` preserves `freeCommon` (rows with `width = 27` still map `j ↦ j`), `balanced`, and `independent`, and makes `freeMap` disjoint from every AIR lane and copy edge. Even at copy-helper denominator poles `z`, `copyLane` (`P6/Payment.lean:52-61`) multiplies the rational constraint by `pd * cd`, so a valid payment witness can satisfy `ValidPayment` universally over `z`.

---

## (c) Deep-Leaf Tolerance and `swapCoins` (`F7: NOT AN ISSUE` for Coupling Soundness)

We audited the coupling construction across `docs/v2-128/lean/P14/Frontier.lean`, `P14/ReplayDeep.lean`, `P14/Match.lean`, `P14/Inject.lean`, and `P14/Hybrid.lean`.

### Injectivity of `swapCoins`

`swapCoins` (`P14/Frontier.lean:672`) is not claimed to be injective on the entire coin space `CoinsFor n r`, nor does the proof require global injectivity. Instead:

1. `swapCoins_inj` (`P14/Hybrid.lean:1801-1871`) proves that `swapCoins` is injective when restricted to the predicate `GoodIdeal` (`P14/Frontier.lean:609`), which conjoins `¬ B1 ∧ ¬ B2 ∧ ¬ B3 ∧ ¬ B4a ∧ ¬ B4b ∧ ¬ B4c ∧ ¬ B4d ∧ ¬ B4e`. The proof recovers `y₁ = y₂` step by step along the adaptive execution trace: the shared coins agree at each `ask` step, and at each `pay` step the real-to-ideal frontier map is recovered because `GoodIdeal` excludes collisions with previously queried or committed digests.
2. `extendInjection` (`P14/Inject.lean:26-81`) proves that any function `f : A → A` on a finite type `A` that is injective on a subset `P : A → Prop` extends to a bijection `π : Equiv.Perm A` agreeing with `f` on every `x` satisfying `P x` (verified independently in `p14_extendInjection_probe`, `P14Probe.lean:289-294`).
3. `compareViews8` (`P14/Inject.lean:169-189`) applies `π` to the uniform distribution on `CoinsFor n r`, obtaining zero statistical loss on `GoodIdeal` and bounding the total variation distance solely by `Pr[¬ GoodIdeal]` plus the single-payment secret-cost term.

### Soundness of Height-1 Deep-Leaf Absorption

When an adversary queries the shared oracle before payment `j` on a leaf preimage `u` whose index lies strictly below the opened Merkle frontier (a deep leaf: `u` is neither opened nor a height-0 frontier sibling of an opened leaf), the real execution hashes `u` through the adversary's cached digest `d` instead of the fresh tape digest `x_u`. In `P14/ReplayDeep.lean` and `P14/Match.lean`, the hybrid absorbs this discrepancy at height 1 (the immediate parent of `u` and its sibling `u'`):

- Because `u` is deep, its sibling `u'` is also unopened, so the sibling leaf digest `x_{u'}` is never disclosed in the proof transcript.
- Under `¬ B4a ∧ ¬ B4b ∧ ¬ B4d`, the adversary has not queried the height-1 parent preimage `branch d x_{u'}` (nor `branch x_u x_{u'}`), and no second-preimage or cross-payment collision hits `branch d x_{u'}`.
- Therefore, when the real prover computes the height-1 parent hash on `branch d x_{u'}`, that query is fresh in the shared oracle table `h0` and can be coupled to receive the unperturbed tape digest `x_{parent}` via `swapCoins`. From height 1 up to the Merkle root, every internal hash matches the ideal execution identically.
- No adversary can detect a pre-payment deep-leaf hit without also querying the sibling `u'` or guessing the 256-bit digest `x_{u'}` to form the height-1 preimage, which requires triggering a two-secret event (`B4a`..`B4e`, bounded by `O(r^2 / 2^512)`). In `P14Probe.lean:297-311`, `p14_deepClear_requires_not_B4b` confirms the exact boundary: if an adversary inserts a pre-payment query on the height-1 parent `branch d x_{u'}` (violating `¬ B4b`), `deepClear` fails as expected.

Both `swapCoins_inj` (`P14/Hybrid.lean:1805`) and `observableFrontier` (`P14/Hybrid.lean:1878`) take `RealWitnesses` as a hypothesis. The coupling proof itself is mathematically sound and uses `RealWitnesses` only to ensure that the real masked witness matches the simulator's distribution on opened coordinates, so repairing F1 makes the coupling non-vacuous without structural changes to `swapCoins`.

---

## (d) Bad Events `B1`..`B4e`, Adaptivity, and Exact Numerics (`F8: NOT AN ISSUE`)

### Verification of Adaptive Query Proofs

We inspected every bad-event bound in `docs/v2-128/lean/P14/Measure.lean`:

- **Adaptive guessing primitives (`P14/Measure.lean:139-214`):** `chance_guess1_adapt` and `chance_guess2_adapt` bound the probability that an adaptive decision tree of depth at most `m` hits a hidden uniform 256-bit secret (or pair of independent secrets) when the tree's outputs and state evolution up to the first hit are invariant under resampling the hidden secret(s).
- **Per-event proofs (`P14/Measure.lean:1339-2366`):** `prob_B1` (`L1339`), `prob_B2` (`L1446`), `prob_B3` (`L1582`), `prob_B4a` (`L1826`), `prob_B4b` (`L1943`), `prob_B4c` (`L2079`), `prob_B4d` (`L2197`), and `prob_B4e` (`L2287`) all instantiate `chance_guess1_adapt` or `chance_guess2_adapt` over `traceIdealOverride`, proving invariance of the ideal view under resampling unopened salts, undisclosed sibling digests, and unhit hash slots (`report8_indep_unopened_salt`, `report8_deepAgree`, `report8_indep_undisclosed_child`, `report8Skip_indep_hashAt`, `traceIdeal_ask_indep_ge`). None of the proofs assume fixed (non-adaptive) queries.
- **Live-attempt weighting:** `attemptLive_prob` bounds the probability that attempt `a : Fin 8` is reached by `Trial.Four.cost ^ a.val`, yielding the geometric factor `∑_{a=0}^7 Trial.Four.cost^a ≈ 1.098592318` in `B2` and `B3` instead of a factor of `8`.

### Independent Exact Rational Recomputation

We recomputed every quantity independently in Python using `fractions.Fraction` at the owner campaign parameters `n = k = p = 2^20 = 1,048,576`, `q = 2^96`, giving:

- `internal = 151,520,064` (private derivation slots per payment across 8 attempts),
- `r = q + 1369 * k + 2^28 * p = 79,228,162,514,264,619,069,956,161,536`,
- `Trial.Four.cost = 0.089744230644080` (exact rational), `geom_sum = 1.098592318178668`.

| Term | Measured Python `Fraction` (scientific) | Bits (`-log2`) | Share of Total | Matches `LEAN-P14.md` / `P14-numbers.txt` |
|---|---|---|---|---|
| `nC` (secret-key / ROM birthday) | `1.434929627468625e-40` | `132.356144` | `23.11%` | Exact |
| `nL` (rejection-window loss) | `2.791696911106839e-61` | `201.156471` | `< 0.01%` | Exact |
| `B1` (pre-payment root/salt collision) | `2.180023758937790e-49` | `161.650133` | `< 0.01%` | Exact |
| `B2` (frontier-sibling guess) | `9.040056653052293e-41` | `133.022720` | `14.56%` | Exact |
| `B3` (unopened-leaf/internal guess) | `3.870068544696123e-40` | `130.924765` | `62.33%` | Exact |
| `B4a` (deep-leaf + parent guess) | `1.235413821472336e-83` | `275.415037` | `< 0.01%` | Exact |
| `B4b` (adversary height-1 parent hit) | `2.470827642944671e-83` | `274.415037` | `< 0.01%` | Exact |
| `B4c` (double-deep collision) | `3.118621442618186e-112` | `370.415038` | `< 0.01%` | Exact |
| `B4d` (cross-payment height-1 collision) | `4.954877548550147e-98` | `323.240104` | `< 0.01%` | Exact |
| `B4e` (deep-leaf sibling pair hit) | `2.470827642944671e-83` | `274.415037` | `< 0.01%` | Exact |
| `badBound` (`B1` + ... + `B4e`) | `4.774074212181377e-40` | `130.621903` | `76.89%` | Exact |
| `campaignBound` (`nC + nL + badBound`) | `6.209003839650002e-40` | `130.242762` | `100.00%` | Exact (`4.733023x` below `2^-128`) |

We verified the maximum campaign size `n` staying at or below `2^-128 = 2.938735877055719e-39` both in Python `Fraction` and in Lean (`p14_numerics_and_threshold_probe`, `P14Probe.lean:314-357`). For both the diagonal schedule (`n = k = p`, `q = 2^96`) and the fixed-`k,p` schedule (`k = p = 2^20`, `q = 2^96`):

- At `n = 4,962,934`: `campaignBound = 2.938735609e-39` (`128.00000013` bits, strictly below `2^-128`).
- At `n = 4,962,935`: `campaignBound = 2.938736201e-39` (`127.99999984` bits, strictly above `2^-128`).

Thus `4,962,934` is confirmed as the exact sharp integer threshold.

---

## (e) Model (`Wire.real`) vs Pinned V2-PIN-1 Prover (`AspisV2Prover/Funs.lean`, `4dced9af`)

We audited the pinned V2-PIN-1 prover (`AspisV2Prover/Funs.lean`, verified SHA-256 `4dced9af8d93dbef2d319e63aecf00a6b27412d048457dbc45b81e44cb43ff9d`), its reconstructed Rust sources (`f5w24_prover.rs`, `f5w24_copy.rs`), and the local source overlays (`docs/v2-128/f5h_privacy.py`, `v2_zkfix_seed.py`, `v2_zkfix_reject.py`, `v2_private_rank.py`) against `Wire.real`.

### Verified Agreements

The domain-separated hash schedule matches byte-for-byte between the pinned prover and `docs/v2-128/lean/P7/Seeds.lean`, `P8/Derivation.lean`, `P9/Tagged.lean`, and `P9/Expanders.lean`: retry seed derivation (`RETRY`), fixture domain tags (`fixture-*`), private attempt derivation (`PRIVATE-ATTEMPT`), domain tags `0x7d`, `0x7e`, `0x7f`, leaf salt schedules (`LEAF-SALTS`, `salt_at`), hiding pads (`H1-PAD`, `H2-PAD`), mask derivation (`MASK-D`), trace-noise domain tag (`TRACE-NOISE`), and folded padding-leaf construction. Furthermore, `build_copy_helper_f5w24` (`f5w24_copy.rs:761-766`) guards both `pd != QM31::ZERO` and `cd != QM31::ZERO` before calling `.try_inv().unwrap()`, and `evaluate_with_selectors_24` (`f5w24_copy.rs:417-418`) multiplies by `pd * cd`, matching `copyLane` (`P6/Payment.lean:52-61`) without panicking at copy poles.

### Departures and Privacy Impact

1. **Free-column placement (`F1: CONFIRMED`, critical):** `P6/Free.lean:42` places free cells at columns `0 .. width - 1`, whereas `is_free_base_cell_24` (`docs/v2-128/f5h_privacy.py:34-58`) places them at `27 - width .. 26`. This breaks satisfiability of `ValidPayment` in Lean and means `Wire.real` does not model the prover's actual base-column masking layout.
2. **Prover error taxonomy, retry boundary, and `getrandom` failure (`F2: CONFIRMED` departure / `PLAUSIBLE` side channel):** `Wire.real` has four outcomes (`failedSeed`, `failedScan`, `exhausted`, `proof attempt bytes`) and assumes an ideal uniform `master_seed`. The pinned prover draws `master_seed` via `getrandom::fill` (`f5w24_prover.rs:1872`, returning `Error::Entropy` on OS failure) and distinguishes `Error::Rejected` (which retries the next attempt in `f5w24_prover.rs:1857`, including `sample_ood_f_simul` failures at `1683-1685`) from fatal errors that abort the loop immediately (`f5w24_prover.rs:1858`): `Error::Semantic` (covering 2-try rejection in `sample_f_uniform_row` at `461` / `absorb_sample` at `1644-1650`, nonce/seed validation, and sumcheck/terminal checks at `1677-1679`), `Error::Query` (`1751`), `Error::Merkle` (`1822`), `Error::Allocation`, and `Error::AttemptsExhausted`. In addition, `prove_f5w24_with_ranks` returns `(proof, ranks, attempt)` whereas `prove_f5w24` suppresses both `ranks` and `attempt`. Exposing `attempt` in `Wire.real` is conservative relative to `prove_f5w24`, whereas exposing `ranks` or internal failure codes to an observer would exceed the modelled transcript.
3. **Unbounded `TRACE-NOISE` rejection loop vs fixed 2-block window (`F3: CONFIRMED` departure / `NOT AN ISSUE` for ROM privacy):** `f5h_privacy.py:70-80` loops with `counter += 1` until each `M31` word is strictly less than `2^31 - 1`. `Wire.real` (`P11/Draw.lean:15-21`, `P9/Expanders.lean:18-35`) caps the draw at 2 hash blocks and returns `failedSeed` if both fail (probability roughly `2^-496` per slot, reflected in `nL ≈ 2.79e-61`). The difference is negligible in the ROM, though variable loop counts could create a minor local timing signal if `TRACE-NOISE` draws are timed.
4. **Lazy attempt derivation vs eager 8-attempt derivation (`F4: CONFIRMED` departure / `NOT AN ISSUE` for ROM privacy):** `prove_f5w24_with_master_seed` (`f5w24_prover.rs:1849-1860`, `AspisV2Prover/Funs.lean:39947-40033`) derives attempt `a`'s private hash material only when all prior attempts returned `Err(Error::Rejected)`. `Wire.real` (`P11/Draw.lean:39-41`, `P11/Online.lean:19-31`) eagerly hashes all 8 attempts (`151,520,064` internal hashes per payment). In the ROM this is strictly conservative (giving the real execution no fewer hidden queries than the prover), while wall-clock timing proportional to attempt count lies outside the decision-tree model.
5. **Non-durable `InMemoryStateOnlyMaskNonceStore` (`F5: PLAUSIBLE` operational hazard):** `f5w24_prover.rs:1513` creates a fresh `InMemoryStateOnlyMaskNonceStore::default()` on every call to `prove_f5w24_attempt`, despite the surrounding comment stating that the attempt nonce is reserved durably. Under fresh CSPRNG `master_seed` values this does not affect privacy, but if a caller or test harness ever replays a `master_seed`, the nonce store provides zero cross-attempt or cross-payment protection.
6. **SIMD SHA-256 (`fast_sha = true`) and concrete SHA-256 vs single ROM (`NOT AN ISSUE` for ROM privacy, open for code refinement):** `f5w24_prover.rs:1252-1277, 1491` routes Merkle leaf and subtree hashing through `speed_kernels` SIMD SHA-256 rather than the generic `hash: H` parameter, and Pass 14 models SHA-256 as a single random oracle `Bytes → Fin (2^256)`. No Lean refinement links `AspisV2Prover/Funs.lean` (`4dced9af`) to `Wire.real`.

---

## (f) Verification Receipts and Provenance

All Lean compilation ran on `BUILD_HOST` under `BUILD_USER` in an isolated sibling workspace created alongside the prepared tree (leaving the prepared tree untouched). Every individual Lean module was compiled in its own single-file cgroup scope (`systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`, `-j1`, Lean `-M6144`, toolchain `leanprover/lean4:v4.32.0`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`).

### Pre-flight and Integrity Checks (Measured)

- **Pin verification:** `bash docs/v2-128/pin_check.sh .` at base commit `f536248865794f7b9cfdf97a2b877a550e10ae4a` passed (`28 passed, 0 failed`).
- **Pass 14 manifest:** `shasum -a 256 -c docs/v2-128/lean/P14.sha256` passed (`36/36 OK`).
- **Forbidden constructs in `docs/v2-128/lean/P14/`:** `0` occurrences of `sorry`, `axiom`, or `native_decide`.
- **Statement audit:** `P14.Audit` compiled cleanly and matched `docs/v2-128/lean/P14-statements.txt` with `0` diff lines across all 453 declarations.
- **Full closure build (398 unique modules: 31 `P14` modules, `Referee.P14Probe`, and 366 transitive dependencies):** exit `0` on all 398 modules; total wall time `1,761.82 s` (`334.01 s` across the 31 `P14` modules); maximum peak RSS `6,282,344 KiB` (`5,019,380 KiB` across `P14`); maximum swap `0`.

### Selected Single-File Build Receipts (Measured, Revision `f53624886579` + `Referee/P14Probe.lean`)

| Target | Source SHA-256 (prefix) | Exit | Wall (s) | Peak RSS (KiB) | Swap | `#print axioms` |
|---|---|---:|---:|---:|---:|---|
| `P6.Free` | `9a4ee465c809` | 0 | 2.64 | 3,419,912 | 0 | standard only |
| `P14.RealArith` | `2cc127263ea5` | 0 | 7.21 | 3,671,916 | 0 | standard only |
| `P14.Causal` | `0215976a0875` | 0 | 16.23 | 3,849,716 | 0 | standard only |
| `P14.ReplayDeep` | `499a2fbcf09c` | 0 | 4.65 | 3,609,536 | 0 | standard only |
| `P14.Match` | `a4e8baa364ad` | 0 | 25.44 | 4,653,100 | 0 | standard only |
| `P14.Inject` | `2e45c38dfb13` | 0 | 2.49 | 3,573,160 | 0 | standard only |
| `P14.Frontier` | `27d176a101fb` | 0 | 5.33 | 3,618,772 | 0 | standard only |
| `P14.Hybrid` | `2fe07cdf3225` | 0 | 16.71 | 4,524,872 | 0 | standard only |
| `P14.Measure` | `4a6b977617f2` | 0 | 168.64 | 5,006,364 | 0 | `[propext, Classical.choice, Quot.sound]` |
| `P14.Owner` | `91117c7c5886` | 0 | 5.92 | 3,623,004 | 0 | `[propext, Classical.choice, Quot.sound]` |
| `P14.Audit` | `a92a2a0c8523` | 0 | 2.99 | 3,540,228 | 0 | 453/453 declarations match `P14-statements.txt` |
| `Referee.P14Probe` | `e770bb2c804f` | 0 | 8.51 | 4,056,208 | 0 | `[propext, Classical.choice, Quot.sound]` (0 warnings, 0 errors) |

Full SHA-256 of `docs/v2-128/lean/Referee/P14Probe.lean`: `e770bb2c804f41fc2b5240ccad58b250dd6b0c930ac4489c04ea95336e176539`.
