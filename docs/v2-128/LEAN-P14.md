# Observable campaign privacy, deep-leaf tolerance, and hashed retries

> **CORRECTION (19 Dec 2026, REFEREE-LEAN-P14): the headline result below is VACUOUS as stated.** `ValidPayment` (P14/Causal.lean:34) is unconditionally false, so `RealWitnesses` is empty and the premises of `campaignPrivacy` (n >= 1), `ownerPrivacy` and `ownerPrivacy130` imply False (referee probes `p14_validPayment_unsat`, `p14_realWitnesses_unsat`). Cause: `Concrete.col` (P6/Free.lean:42) maps free coordinates to the leading columns 0..width-1 instead of the trailing columns 27-width..26 used by the prover (f5h_privacy.py `is_free_base_cell_24`). The 130.24-bit figure is therefore not established. The simulator's witness independence, the coin pairing, the adaptive bad-event bounds and the arithmetic were checked and stand. A repair pass (P15) fixes the column map and must exhibit a concrete nontrivial witness satisfying the premises.


Inside the Lean random-oracle model of the Aspis V2 payment campaign, I replaced the unsatisfiable store-comparison premise of [Pass 12](LEAN-P12.md) with an observable-only frontier hybrid for real masked payment arithmetic. Across a campaign of \(n = k = p = 2^{20}\) payments and \(q = 2^{96}\) external oracle queries, I proved in [Owner.lean](lean/P14/Owner.lean) that the statistical distance between the real adaptive campaign (`Wire.real`) and the witness-independent lazy simulator (`Wire.interact`) is at most `campaignBound (2^20) (2^96) (2^20) (2^20)`, which equals approximately \(6.209003839650002 \cdot 10^{-40}\), or **130.242762 bits** (strictly below \(2^{-130}\) and a factor of \(4.733\) below \(2^{-128}\)), with no unobserved-store charge and no grinding. The largest payment count keeping this proved bound at or below \(2^{-128}\) is **\(n = 4{,}962{,}934\)** (about \(2^{22.242762}\)), both when \(k = p = 2^{20}\) is held fixed and when \(n = k = p\) scales along the diagonal.

Target not yet established for overall classical security above 128 bits without grinding for Aspis V2 verification and pool settlement in one Solana transaction within 1,300,000 CU. The bound proved here applies to the Lean random-oracle model `Wire.real` against `Wire.interact`; establishing overall system security still requires proving Rust-to-model refinement for the prover and SBF v3 verifier and pool artefacts, verifier acceptance of simulated proofs, executable soundness and concrete geometry, extraction cost metering, ArkLib Lean 4.36 unification, Poseidon2 spend semantics, and SHA-256 collision accounting.

## Before and after: replacing `exposureCost` with `RealWitnesses`

In [Pass 12](lean/P12/Owner.lean), `Wire.ownerView` deduced statistical distance at most \(2^{-128}\) at \(n = k = p = 2^{20}\) and \(q = 2^{96}\) under the assumption `Wire.exposureCost e family w t ≤ Wire.residual`. In [Pass 13](LEAN-P13.md), I proved in `ownerObstruction` that this hypothesis is false for every choice of payment arithmetic, because `Wire.exposureCost` charges discrepancies between hidden entries of the real and ideal oracle stores even when a client ignores every oracle answer and sees identical distributions under both executions.

In Pass 14, I removed `Wire.exposureCost` completely and proved privacy directly over the adversary's observable view, which consists of every oracle answer returned to the client and every serialised `Wire.Result` (`65,372`-byte proof satisfying `Sequential.format`, or one of the failure codes `failedSeed`, `failedScan`, `exhausted`). The only witness hypothesis is `RealWitnesses e family w actOf`, which requires every payment in the family to use the real masked payment arithmetic (`realArith`) on an inactive-balanced base trace (`normal t`) that satisfies all 33 payment AIR and copy-argument row constraints and all 4 helper column sum constraints (`ValidPayment`).

| Aspect | Pass 12 (`Wire.ownerView`) | Pass 14 (`campaignPrivacy` / `ownerPrivacy`) |
|---|---|---|
| Target experiment | `Wire.real` vs `Wire.interact` for adaptive `Client I V n r` | Identical (`Wire.real` vs `Wire.interact`, untouched `Wire.interact`) |
| Witness premise | Arbitrary `Online.Witness` plus `Wire.exposureCost ≤ Wire.residual` (proved unsatisfiable in P13) | `RealWitnesses e family w actOf` (`IsRealMasked` and `ValidPayment`) |
| Unobserved store charge | Charged every hidden key read under a shared future table (`> 181×` allowance) | Zero charge for unobserved store differences; charges only observable bad events `B1`..`B4e` |
| Leaking arithmetic probes | Rejected by `exposureCost`, which also rejected honest arithmetic | `leakArith` and `bodyLeakArith` provably fail `RealWitnesses` (`realWitnesses_rejects_leak`, `realWitnesses_rejects_bodyLeak`) |
| Proved bound at \(n=k=p=2^{20}, q=2^{96}\) | Unconditional bound collapsed to `1` (`0` bits) | `6.209004e-40` (**130.242762 bits**, proved `< 2^-130 < 2^-128`) |
| Largest \(n\) keeping \(\le 2^{-128}\) | None (P12 premise ruled out for every \(n \ge 6{,}073\)) | **\(4{,}962{,}934\)** (fixed \(k=p=2^{20}\) and diagonal \(n=k=p\)) |

### Exact headline theorem statements

In [Measure.lean](lean/P14/Measure.lean), the general campaign privacy theorem is:

```lean
theorem campaignPrivacy {I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V n r)
    (q k p : ℕ) (queries : r ≤ q + 1369 * k + 2^28 * p)
    (hreal : RealWitnesses e family w actOf) :
    Close (real e family w t) (interact e family t start) (campaignBound n q k p)
```

where `campaignBound n q k p` sums the P10/P11 200-seed-group private derivation cost, the private sampling floor, and the eight observable bad-event bounds `B1` through `B4e`:

```lean
def campaignBound (n q k p : ℕ) : ℝ :=
  (n : ℝ) * (Secret.cost internal 200 (Strict.limit n q k p) radix + Strict.loss) +
  badBound n (q + 1369 * k + 2^28 * p)
```

Specialising to the owner's stated campaign parameters and to the sharp payment-count threshold in [Owner.lean](lean/P14/Owner.lean) gives:

```lean
theorem ownerPrivacy130 {I V : Type} {r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V (2 ^ 20) r)
    (queries : r ≤ 2 ^ 96 + 1369 * 2 ^ 20 + 2 ^ 28 * 2 ^ 20)
    (hreal : RealWitnesses e family w actOf) :
    Close (real e family w t) (interact e family t start) (dy 130)

theorem ownerPrivacy {I V : Type} {r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V (2 ^ 20) r)
    (queries : r ≤ 2 ^ 96 + 1369 * 2 ^ 20 + 2 ^ 28 * 2 ^ 20)
    (hreal : RealWitnesses e family w actOf) :
    Close (real e family w t) (interact e family t start) (dy 128)

theorem ownerPrivacyMaxN {I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V n r)
    (hn : n ≤ 4962934)
    (queries : r ≤ 2 ^ 96 + 1369 * n + 2 ^ 28 * n)
    (hreal : RealWitnesses e family w actOf) :
    Close (real e family w t) (interact e family t start) (dy 128)
```

## Hidden leaf min-entropy and why padding-leaf hits are not bad events

Earlier Pass 14 commits ([Hits.lean](lean/P14/Hits.lean), [Campaign.lean](lean/P14/Campaign.lean), [Limit.lean](lean/P14/Limit.lean), [Issued.lean](lean/P14/Issued.lean)) proved that a single fixed query bucket of size \(q = 2^{96}\) hits at least one hidden padding leaf of the folded tree across \(n\) payments with probability at least `lowerHit n = n * 1414106 / 2^160`, crossing \(2^{-128}\) at \(n = 3{,}037\) (`hitBoundary`) and exceeding \(345 \cdot 2^{-128}\) at \(n = 2^{20}\) (`literalHit`). Two questions arose from that bound: what the true min-entropy of each hidden leaf input is in the real V2 prover versus the Lean model, and whether hitting a padding leaf yields a distinguishing attack.

### Min-entropy in the real V2 prover versus the Lean model

Every hidden leaf input has **256 bits of min-entropy** in both the real V2 prover and the Lean model.

In the real V2 design-of-record prover, `prove_f5w24_with_ranks` in [v2_zkfix_seed.py](v2_zkfix_seed.py) draws a fresh 32-byte `master_seed` from the platform CSPRNG (`getrandom::fill` natively, `crypto.getRandomValues` in WebAssembly). For each retry attempt, the prover derives an attempt seed via `raw_hash(&[b"UNPROVED:V2:F5W24:RETRY", master_seed, &[attempt]])`, derives three 32-byte tree salt seeds via `derive_salt_seed(hash, &salt_seed, &ctx_bytes, tag)` in [ram_reduce.py](ram_reduce.py), and computes each leaf's 32-byte salt as `salt_at(hash, salt_seed, u) = hash.digest(&[seed, &(u as u32).to_le_bytes()])`. In the folded tree ([bincu_gaff.py](bincu_gaff.py) and the frozen \(2^{21}\)-fibre prover in [domain2_speed.py](domain2_speed.py)), active leaves hash `[0x10, 0x72] || payload || salt` with a 160-byte payload, while the \(3 \cdot 2^{19} = 1{,}572{,}864\) inactive padding leaves hash `[0x10, 0x72] || [0u8; 160] || salt` via `hash_folded_inactive_g_batch` and `private_leaf_hash_with_digest`.

In the Lean model, [P13/Buckets.lean](lean/P13/Buckets.lean) models every digest and salt as an element of `Digest = Fin (2^256)` and defines `blank d = [0x10, 0x72] ++ List.replicate 160 0 ++ octets d`, matching the real prover's padding-leaf format byte for byte. [P13/Folded.lean](lean/P13/Folded.lean) indexes the \(1{,}572{,}864\) inactive folded leaves (`Inactive = Fin 1572864`, `padLeaf j = 524288 + j`). The denominator \(2^{160}\) in `lowerHit n` arises because `Buckets.lean` partitions the \(2^{256}\) salt space into `Bucket = Fin (2^160)` classes of `Offset = Fin (2^96)` offsets, so querying one bucket consumes the entire \(q = 2^{96}\) query budget. Consequently, \(1{,}414{,}106 / 2^{160}\) is the generic multi-target hit probability \(q \cdot (0.9 \cdot 1{,}571{,}232) / 2^{256}\) for \(q = 2^{96}\) queries against \(1{,}572{,}864\) independent 256-bit salts, and does not indicate 160-bit entropy.

### Why padding-leaf hits give zero distinguishing advantage

A hit on a padding leaf gives an attacker zero advantage for two independent reasons. First, a padding leaf input `blank d = [0x10, 0x72] ++ 0^160 ++ d` is independent of the witness because its payload consists of 160 zero bytes, so a simulator can sample padding salts and padding leaf hashes in the exact same way as the real prover, and hitting a padding-leaf input reveals nothing about the witness. Second, without modifying `Wire.interact` to pre-populate padding leaves, the observable frontier hybrid in [ReplayDeep.lean](lean/P14/ReplayDeep.lean) through [Measure.lean](lean/P14/Measure.lean) proves that a single query hitting any deep hidden leaf (whether an inactive padding leaf or an unopened active leaf whose sibling is also unopened) cannot be detected by an adaptive distinguisher.

## Deep-leaf tolerance and the frontier hybrid

In each payment's winning attempt, the verifier opens 21 positions across three binary Merkle trees of height 21 (\(N = 2^{21}\) leaves per tree). Define a **frontier leaf** (`isFrontierLeaf` in [ReplayDeep.lean](lean/P14/ReplayDeep.lean)) to be a leaf `u` in tree `(i, t)` on the winning attempt `i` such that either `u` is one of the 21 opened leaves or `u` is the height-0 sibling of an opened leaf (`location t l / 2 = u.val / 2`). There are at most \(3 \cdot 21 \cdot 2 = 126\) frontier leaves per payment. Every other leaf across all three trees and all eight attempts is a **deep leaf** (`isDeepLeaf`).

Deep-leaf tolerance handles both pre-payment and post-payment external queries to deep leaves without charging the \(O(n q N / 2^{256})\) single-leaf hit rate:

1. **Pre-payment deep-leaf hits (`ReplayDeep.lean`, `Match.lean`).** Suppose the adversary queried a deep leaf key `k` before payment `m`, so the real oracle store `h0` already holds some uniform digest `d` at `k` that differs from payment `m`'s reserved tape word `x_u`. Under `deepClear`, no live non-deep event has a matching key in `h0`, the pre-hit digest `d` is distinct from every word of `x` (`¬B4d`), the sibling leaf `u'` of `u` is not also pre-hit (`¬B4a`), and the perturbed height-1 parent input `branch d x_{u'}` (or `branch x_{u'} d`) is absent from `h0` (`¬B4b`). During `replaySlots`, the prover reads `h0 k = some d` at leaf `u` and therefore queries its height-1 parent `qp` with `branch d x_{u'}` instead of `branch x_u x_{u'}`. Because `branch d x_{u'}` is fresh in `h0`, the oracle assigns the height-1 parent its unperturbed tape digest `x_qp`. The mismatch is thus absorbed at height 1 and never propagates to height 2 or higher, to any Merkle root, to any disclosed opening path, or to any transcript challenge. [Match.lean](lean/P14/Match.lean) proves that under `deepClear`, the real execution `runPayment` produces the **exact same `Outcome`** as the ideal attempt-indexed projection `report8`.
2. **Post-payment deep-leaf hits (`Frontier.lean`, `Hybrid.lean`).** Suppose the adversary queries a deep leaf key `b` at external query index `j` after payment `m` has finished (where `b` is fresh in the ideal store). In the real execution, payment `m` stored `(b, x_u)` in `hR`, so query `j` returns `x_u`. In the ideal execution (`report8` plus `publish`), only disclosed keys enter `hI`, so `b` is absent and query `j` returns the fresh ask coin `y.2 j`. To couple the two distributions, [Frontier.lean](lean/P14/Frontier.lean) defines the swap map `φ = swapCoins`, which exchanges `y.1 m (Online.slot ev)` with `y.2 j` for every post-payment deep-leaf hit `(j, m, ev)`. Because changing deep-leaf output slots leaves `report8` unchanged (`report8_deepAgree`) and leaves every non-deep event and every deep leaf key unchanged (`replay_leafKey_eq`), executing the real campaign on `φ y` stores `y.2 j` at `b` during payment `m` and returns `y.2 j` when the client asks `b` at query `j`.

On `GoodIdeal` (the complement of `B1 ∨ B2 ∨ B3 ∨ B4a ∨ B4b ∨ B4c ∨ B4d ∨ B4e`), `swapCoins_coupled` in [Hybrid.lean](lean/P14/Hybrid.lean) proves exact equality of the full observable views (`view8 false (φ y) = view8 true y`), and `swapCoins_inj` proves `φ` is injective on `GoodIdeal`. Extending `φ` to a permutation `π` of `CoinsFor n r` via `extendInjection` ([Inject.lean](lean/P14/Inject.lean)) transfers the uniform coin distribution with zero loss on `GoodIdeal`, yielding `observableFrontier`.

### Bad events `B1` through `B4e`

In [Measure.lean](lean/P14/Measure.lean), every bad event is bounded by adaptive coordinate-guessing lemmas (`chance_guess1_adapt`, `chance_guess2_adapt`) on `CoinsFor n r`:

- **`B1` (internal tape collisions):** Two distinct `(payment, slot)` coordinates across all \(n B\) tape words collide, bounded by \((n B)^2 / 2^{256}\).
- **`B2` (frontier-leaf hits):** An external query hits one of the at most 126 frontier leaves of payment `m` (before payment `m`, or an unopened height-0 sibling after payment `m`), bounded by \(126 n r / 2^{256}\).
- **`B3` (live transcript-key hits):** An external query hits a live transcript key of attempt `i` (245 slots per attempt, split across pre-payment and non-winning post-payment cases with factor 491), weighted by the geometric probability `attemptLive_prob` that attempt `i` is reached (\(\le (\text{Trial.Four.cost})^i\)), bounded by \(491 \left(\sum_{i=0}^7 \text{cost}^i\right) n r / 2^{256}\).
- **`B4a`..`B4e` (two-secret deep-leaf and internal-node events):** Hitting both sibling deep leaves of a height-1 parent (`B4a`), hitting one deep leaf and querying a branch containing its sibling's digest (`B4b`), directly querying an undisclosed internal branch node with both child digests (`B4c`), or a fresh deep-leaf ask answer colliding with a payment word (`B4d`) or a later ask coin (`B4e`). Every event in `B4a`..`B4e` requires two independent 256-bit matches and carries denominator \(2^{512}\).

## Real masked payment arithmetic and witness-leak probes

In [Masks.lean](lean/P14/Masks.lean), [RealArith.lean](lean/P14/RealArith.lean), [Instance.lean](lean/P14/Instance.lean), [Attempted.lean](lean/P14/Attempted.lean), and [Causal.lean](lean/P14/Causal.lean), I instantiated `Online.Arithmetic` with `realArith`, matching the P4–P11 masking, inactive balancing (`maskBalanced`), displacement, batched opening, folded leaves, and terminal constraint evaluation. Under `ValidPayment`, `Causal.lean` proves that all 56 transcript body rows and all 3 Merkle trees depend only on transcript slots strictly prior to their execution tick, so the initial sumcheck claim at row 16 equals the mask polynomial's hypercube sum independently of \(\eta\) and the sumcheck points.

Because `campaignPrivacy` requires `RealWitnesses e family w actOf`, both witness-leaking probes fail its hypotheses unconditionally:
- `leakProbe_fails` ([Instance.lean](lean/P14/Instance.lean)) and `realWitnesses_rejects_leak` ([Owner.lean](lean/P14/Owner.lean)) prove that setting the columns to zero and returning a secret bit in `body` (`leakArith secret`, the Pass 11/12 leak probe) contradicts `IsRealMasked` and `RealWitnesses`.
- `bodyLeakProbe_fails` and `realWitnesses_rejects_bodyLeak` prove that even keeping honest columns while leaking a constant secret bit in `body` (`bodyLeakArith`) contradicts `IsRealMasked` and `RealWitnesses`.

## Conditional distribution of later retries (attempts 2..8)

Extending Pass 13's first-attempt hashed-challenge result across all eight attempts, [Clock.lean](lean/P14/Clock.lean), [Keys.lean](lean/P14/Keys.lean), [Frames.lean](lean/P14/Frames.lean), [Step.lean](lean/P14/Step.lean), [Replay.lean](lean/P14/Replay.lean), and [History.lean](lean/P14/History.lean) prove in `joint` that for any store `h` covered by a finite set `S` and any complete universe `R`, the full stopped 8-attempt execution record `hashedHistory` (containing each reached attempt's rank decision, outside circle triple, ordinary draws, and scan set) is within `TrialHash.cost S.card = B(B + 6|S|) / 2^256` of the independent uniform-pool 8-attempt history `history`.

In [Ratio.lean](lean/P14/Ratio.lean), [Prior.lean](lean/P14/Prior.lean), [Product.lean](lean/P14/Product.lean), and [Condition.lean](lean/P14/Condition.lean), I proved in `later` that for every attempt index `i : Fin 8`, every past event `E` depending only on attempts `< i` (including reaching retry attempts 2 through 8 after earlier guard rejections), and every randomised test `T` on attempt `i`'s outcome, whenever the conditioning event has positive probability `massE > 0`, the conditional probability under the hashed transcript differs from the independent single-attempt pool probability by at most \(2 \cdot \text{TrialHash.cost}(|S|) / \text{massE}\).

## Exact campaign numerics

All exact rational fractions are recorded in [P14-numbers.txt](lean/P14-numbers.txt) and verified by [p14_check.py](p14_check.py). At \(n = k = p = 2^{20}\) and \(q = 2^{96}\), we have \(r = q + 1369k + 2^{28}p = 79{,}228{,}162{,}514{,}264{,}619{,}069{,}956{,}161{,}536\), \(T_n = r + 2^{28}n\), `Trial.Four.cost` \(\approx 0.089744230644\), and \(\sum_{i=0}^7 \text{cost}^i \approx 1.098592318179\). Every figure below is proved in exact arithmetic; decimal entries are rounded.

| Term at \(n = k = p = 2^{20}, q = 2^{96}\) | Formula | Value (rounded) | \(-\log_2\) (bits) | Share of total |
|---|---|---:|---:|---:|
| Private derivation (`nC`, 200 seed groups) | \(n(B^2 + 200(1 + T_n))/2^{256}\) | `1.434930e-40` | `132.356144` | `23.11%` |
| Private sampling floor (`nL`) | \(n L\) | `2.791697e-61` | `201.156471` | `0.00%` |
| `B1` (internal tape collisions) | \((n B)^2 / 2^{256}\) | `2.180024e-49` | `161.650133` | `0.00%` |
| `B2` (frontier-leaf hits, 126 per payment) | \(126 n r / 2^{256}\) | `9.040057e-41` | `133.022720` | `14.56%` |
| `B3` (live transcript-key hits) | \(491 (\sum_{i=0}^7 \text{cost}^i) n r / 2^{256}\) | `3.870069e-40` | `130.924765` | `62.33%` |
| `B4a` (both sibling deep leaves hit) | \(24 n (N/2) r^2 / 2^{512}\) | `1.235414e-83` | `275.415037` | `0.00%` |
| `B4b` (deep leaf hit + sibling in branch) | \(48 n (N/2) r^2 / 2^{512}\) | `2.470828e-83` | `274.415037` | `0.00%` |
| `B4c` (direct undisclosed branch query) | \(24 n (N - 1) r / 2^{512}\) | `3.118621e-112` | `370.415038` | `0.00%` |
| `B4d` (fresh deep-leaf answer = tape word) | \(24 n N r (n B) / 2^{512}\) | `4.954878e-98` | `323.240104` | `0.00%` |
| `B4e` (fresh deep-leaf answer = later ask) | \(24 n N r^2 / 2^{512}\) | `2.470828e-83` | `274.415037` | `0.00%` |
| **`badBound` (`B1`..`B4e`)** | Sum of `B1`..`B4e` | **`4.774074e-40`** | **`130.621903`** | **`76.89%`** |
| **Total `campaignBound`** | `n(C + L) + badBound` | **`6.209004e-40`** | **`130.242762`** | **`100.00%`** |
| Owner target (\(2^{-128}\)) | \(2^{-128}\) | `2.938736e-39` | `128.000000` | `4.733×` total |

For the largest payment count keeping `campaignBound` at or below \(2^{-128}\) with \(q = 2^{96}\), [Owner.lean](lean/P14/Owner.lean) proves the exact equivalence `campaignBound n (2^96) (2^20) (2^20) ≤ dy 128 ↔ n ≤ 4962934` (`owner_largest_fixed`) and `campaignBound n (2^96) n n ≤ dy 128 ↔ n ≤ 4962934` (`owner_largest_diag`):
- At \(n = 4{,}962{,}934\): `2.9387356092756633e-39` (`128.00000013` bits, fixed \(k=p=2^{20}\)) and `2.9387356092757024e-39` (`128.00000013` bits, diagonal \(n=k=p\)).
- At \(n = 4{,}962{,}935\): `2.9387362014124146e-39` (`127.99999984` bits, fixed) and `2.9387362014124530e-39` (`127.99999984` bits, diagonal).

## Remaining obligations

Within privacy, four items remain outside the proved Lean model theorem: proving that the Rust prover (`f5w24_prover.rs` and `f5w24_rank.rs`) refines `Wire.real` and `RealWitnesses` (including `ValidPayment` for actual payment witnesses), proving that simulated proofs from `Wire.interact` pass the executable verifier in addition to `Sequential.format`, bounding the simulator's running time, and covering out-of-model channels including prover wall-clock timing. Overall classical security above 128 bits without grinding also requires closing executable verifier soundness, concrete geometry and inverse parsing, Lean 4.36 ArkLib unification, Poseidon2 spend semantics, SHA-256 collision accounting, extraction cost metering, and SBF v3 verifier and pool refinement.

## Evidence and reproduction

I worked on branch `v2-128-lean-p14` from `440f3075ae8` with the experimental Rust overlay base unchanged at `43efee80665356da7e07ca4cbb9617f7f1f01cbc` and zero edits outside `docs/v2-128`. All 31 Lean 4.32.0 modules in `docs/v2-128/lean/P14/` compiled sequentially one file at a time against the existing P12/P13 dependency objects with zero `sorry`, zero `native_decide`, zero new axioms, exit status 0, and zero swaps. Across all 31 targets recorded in [P14-receipts.tsv](lean/P14-receipts.tsv), the measured total wall time was **527.23 seconds** (`Measure.lean` 342.15 s, `Masks.lean` 27.07 s, `Match.lean` 16.53 s, `Hybrid.lean` 15.25 s, `Owner.lean` 11.50 s, `Audit.lean` 9.54 s) and the maximum peak RSS was **4,601,856,000 bytes** (4.29 GiB, on `Masks.lean`; `Measure.lean` peaked at 4,183,801,856 bytes).

The full declaration types and `#print axioms` outputs for all **453** named declarations across the 30 source modules are recorded in [P14-statements.txt](lean/P14-statements.txt) from [Audit.lean](lean/P14/Audit.lean). Every declaration depends only on a subset of `{Classical.choice, Quot.sound, propext}`, with 2 declarations depending on no axioms.

To reproduce from the pinned Lean 4.32.0 project (`AspisFormal`), set `ROOT` to `docs/v2-128/lean`, `CACHE` to a clean object directory containing `P14`, and `DEPS` to the compiled P12/P13 dependency objects, and compile each target in the topological order listed in [P14-receipts.tsv](lean/P14-receipts.tsv):

```sh
LEAN_PATH="$CACHE:$DEPS" LEAN_NUM_THREADS=1 /usr/bin/time -l lake env lean -j1 -M6144 \
  --root="$ROOT" -o "$CACHE/P14/$NAME.olean" "$ROOT/P14/$NAME.lean"
```

From `docs/v2-128`, verify all exact fractions, declaration coverage, axiom lists, receipts, and [file digests](lean/P14.sha256) with:

```sh
python3 -B p14_check.py
shasum -a 256 -c lean/P14.sha256
```
