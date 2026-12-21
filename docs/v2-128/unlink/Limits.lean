import unlink.Public
import unlink.Combined

/-!
# Derived Simulated-Overhead Count and Kernel-Checked Numerical Campaign Bounds

Updates `simOverhead` per `REFEREE-UNLINK2.md` §4.2 & §8(3) with the exact
HKDF-SHA256 compression-block counts (`13` recipient + `17` change = `30`
blocks) and carrier-binding / request-hash SHA-256 blocks (`7 + 2 = 9`),
yielding:

* `transferEnvShaBlocks = 21 + 4 + 30 + 23 + 2 + 7 + 2 = 89` (up from `64`)
* `depositEnvShaBlocks = 4 + 17 = 21` (up from `12`)
* `simOverhead a n d = a + 3093 * n + 48 * d`
* `simOverhead 1 (2^20) (2^20) = 3,293,577,217` (`≈ 2^31.617 < 2^32`)
* `simOverhead (2^20) (2^20) (2^20) = 3,294,625,792` (`≈ 2^31.618 < 2^32`).

Note on scope: `simOverhead` is an arithmetic SHA-256 and Poseidon2-24
primitive-call estimate rather than a Lean `Budget.paid` proof on a compiled
simulator. Non-SHA-256 symmetric/KEM primitives (`X-Wing` encapsulation /
decapsulation and `ChaCha20-Poly1305` sealing / opening) are charged separately
inside the concrete envelope reductions (`EnvelopeReductions.maxReductionOverhead`,
whose overhead is `≈ 35 * 2^40 < 2^46` at `2^20`, fitting well inside the
`2^96 + 2^48` envelope work cap).

Proves:
1. `simOverhead_breakdown` and `simOverhead_values`.
2. `regime_through_127`: `Q + simOverhead a (2^20) (2^20) < 2^128` for all
   `a ≤ 2^20` and `Q ≤ 2^127`.
3. `exactMultiAccountLoss`, `exactSingleKeyLoss`, `exactLoss`.
4. `numericalSingleKey`, `numericalSingleKeyHideRecipients`, `numericalFreshKey`:
   kernel-checked numerical enclosures built directly on the concrete metered
   `Combined.combinedSingleKey` / `Combined.combined` theorems (no uninterpreted
   meters, no abstract `EnvelopeReductions`, no abstract `OpaqueConstruction`).
5. `publicDistance` and `singleSource`.
-/

noncomputable section
namespace V2Model.FG.Unlink
open V2.ZK3 V2.Funds.BoundedCollision V2.Funds.UtxoConservation24 V2Model V2Model.Env
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option exponentiation.threshold 512

/-! ## 1. Trivial Public-Output Visibility and Single-Source Determinism -/

/-- Public-output visibility (expected and harmless in every UTXO pool):
a transaction publishes its own output commitments on chain, so two fixed
payments with distinct `changeCommitment` have statistical distance `1`. -/
theorem publicDistance {X : Type} (p q : PublicPayment24)
    (d : p.changeCommitment ≠ q.changeCommitment) (l r : PMF X)
    (ε : ℝ) (h : Close (l.map (fun x => (p, x))) (r.map (fun x => (q, x))) ε) :
    1 ≤ ε := by
  have b := h (fun z => PMF.pure (decide (p.changeCommitment = z.1.changeCommitment)))
  simpa [PMF.bind_map, Function.comp_def, d, PMF.bind_const, yes] using b

/-- A single eligible source determines the input even for a passive observer. -/
theorem singleSource {A : Type} (eligible : Finset A) (a b : A)
    (ha : a ∈ eligible) (hb : b ∈ eligible) (one : eligible.card = 1) : a = b := by
  obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp one
  exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm

/-! ## 2. Derived Simulated-Overhead Estimate (`3,293,577,217 ≈ 2^31.62`) -/

/-- Worst-case SHA-256 compression blocks per simulated STARK proof
(`493` transcript + `2,479` Merkle = `2,972`, `REFEREE-WORK.md` §4.3). -/
def starkSimShaBlocks : ℕ := 493 + 2479

/-- Exact SHA-256 compression blocks per private transfer envelope, adapter
binding, and carrier/request hashing (`wallet/src/envelope_v2.rs`,
`REFEREE-UNLINK2.md` §4.2):
* `recipient_kdf_salt` (`40 + 152 + 1120 = 1312` B): `Work.blocks 1312 = 21`
* `change_kdf_salt` (`37 + 152 + 24 = 213` B): `Work.blocks 213 = 4`
* `HKDF-SHA256` recipient (`4` Extract + `4` `T(1)` + `5` `T(2)` = `13`) +
  change (`4` Extract + `4` `view_tag` + `4` `T(1)` + `5` `T(2)` = `17`): `30`
* `delivery_digest_24` (`24 + 1248 + 152 = 1424` B): `Work.blocks 1424 = 23`
* Adapter `binding_24` (`118` B): `Work.blocks 118 = 2`
* Carrier binding (`429` B): `Work.blocks 429 = 7`
* Request hash (`60` B): `Work.blocks 60 = 2`
Total: `89` SHA-256 compression blocks per transfer. -/
def transferEnvShaBlocks : ℕ :=
  Work.blocks 1312 + Work.blocks 213 + (13 + 17) +
  Work.blocks 1424 + Work.blocks 118 + Work.blocks 429 + Work.blocks 60

/-- Exact SHA-256 compression blocks per deposit envelope (`change_kdf_salt` +
`HKDF-SHA256` change): `4 + 17 = 21`. -/
def depositEnvShaBlocks : ℕ := Work.blocks 213 + 17

/-- Arithmetic SHA-256 and Poseidon2-24 simulated-overhead estimate for `a`
accounts, `n` honest spends, and `d` honest deposits (non-SHA-256 primitives
`X-Wing` and `ChaCha20-Poly1305` are tracked separately in
`EnvelopeReductions.maxReductionOverhead`):
* `a + 5n`: private Poseidon2-24 calls (`a` owner hashes + `5n` spend calls);
* `3n`: public note-commitment Poseidon2-24 calls;
* `24n`: Pool Merkle-forest Poseidon2-24 updates;
* `2972n`: worst-case simulated STARK SHA-256 blocks;
* `89n`: transfer envelope, adapter, carrier, and request SHA-256 blocks;
* `27d + 21d`: deposit salt, commitment, Merkle-forest, and envelope calls. -/
def simOverhead (a n d : ℕ) : ℕ :=
  a + (5 + 3 + 24 + starkSimShaBlocks + transferEnvShaBlocks) * n +
    (27 + depositEnvShaBlocks) * d

theorem simOverhead_breakdown :
    starkSimShaBlocks = 2972 ∧
    transferEnvShaBlocks = 89 ∧
    depositEnvShaBlocks = 21 ∧
    (∀ a n d, simOverhead a n d = a + 3093 * n + 48 * d) := by
  refine ⟨by decide, by decide, by decide, fun a n d => ?_⟩
  unfold simOverhead starkSimShaBlocks transferEnvShaBlocks depositEnvShaBlocks Work.blocks
  ring

theorem simOverhead_values :
    simOverhead 1 (2 ^ 20) (2 ^ 20) = 3293577217 ∧
    simOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20) = 3294625792 ∧
    simOverhead 1 (2 ^ 20) (2 ^ 20) < 2 ^ 32 ∧
    simOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20) < 2 ^ 32 := by
  rw [simOverhead_breakdown.2.2.2, simOverhead_breakdown.2.2.2]
  norm_num

/-- Total work `Q + simOverhead a (2^20) (2^20)` remains strictly inside
Poseidon2-24's `128`-bit cryptanalytic regime (`t < 2^128`) for every
`a ≤ 2^20` and every attacker query budget `Q ≤ 2^127`. -/
theorem regime_through_127 {a Q : ℕ} (ha : a ≤ 2 ^ 20) (hQ : Q ≤ 2 ^ 127) :
    Q + simOverhead a (2 ^ 20) (2 ^ 20) < 2 ^ 128 := by
  rw [simOverhead_breakdown.2.2.2]
  omega

/-! ## 3. Exact Closed-Form Loss Formulas -/

theorem exactMultiAccountLoss {a n t : ℕ} (paid : a + 5 * n ≤ t) :
    multiAccountLoss a n t =
      (2 * ((a + 5 * n : ℕ) : ℝ) * (t : ℝ) + 1) / (2147483647 : ℝ) ^ 6 := by
  have eq : Capacity.exclusions (a + 5 * n) (t - (a + 5 * n)) = 2 * (a + 5 * n) * t + 1 := by
    unfold Capacity.exclusions
    generalize h : t - (a + 5 * n) = q
    have e : t = q + (a + 5 * n) := by omega
    rw [e]; ring
  rw [multiAccountLoss, eq]
  push_cast
  rfl

theorem exactSingleKeyLoss {n t : ℕ} (paid : 5 * n + 1 ≤ t) :
    singleKeyLoss n t =
      ((10 * (n : ℝ) + 2) * (t : ℝ) + 1) / (2147483647 : ℝ) ^ 6 := by
  unfold singleKeyLoss
  rw [exactMultiAccountLoss (by omega)]
  push_cast
  ring

theorem exactLoss {n t : ℕ} (paid : 6 * n ≤ t) :
    loss n t = (12 * (n : ℝ) * (t : ℝ) + 1) / (2147483647 : ℝ) ^ 6 := by
  unfold loss
  rw [exactMultiAccountLoss (by omega)]
  push_cast
  ring

/-! ## 4. Kernel-Checked Numerical Bounds (Concrete Metered Reductions) -/

/-- Exact combined envelope work cap at the `2^20` operating point:
`Q = 2^96`, `simOverhead`, and `maxReductionOverhead (2^20) (2^20) (2^20) (2^20)`
all fit strictly below `2^96 + 2^48`. -/
theorem envWorkCap_le_48 :
    2 ^ 96 + simOverhead 1 (2 ^ 20) (2 ^ 20) +
      maxReductionOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20) (2 ^ 20) ≤ 2 ^ 96 + 2 ^ 48 ∧
    2 ^ 96 + simOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20) +
      maxReductionOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20) (2 ^ 20) ≤ 2 ^ 96 + 2 ^ 48 := by
  rw [simOverhead_values.1, simOverhead_values.2.1]
  unfold maxReductionOverhead
  norm_num

/-- Exact kernel-checked numerical enclosure for the **single-key V2 wallet**
(`a = 1`, `n = d = u = n_rec = n_chg = q_D = 2^20`, `n_e = 2^21`, `u_hkdf = 2^21`,
`Q = 2^96`, `t_D1 = 2^96 + simOverhead 1 (2^20) (2^20)`,
`t_env = t_D1 + maxReductionOverhead (2^20) (2^20) (2^20) (2^20)`) with
`hideRecipients = false`:
* ideal-permutation D1 term `< 8.4704 × 10^-21` (`≈ 2^-66.678`);
* total composed gap (including `PRIV3`, `XWingMultiINDCCA`, `HkdfSha256MultiPRF`
  at `u_hkdf = 2^21`, and `ChaCha20Poly1305MultiAEAD`) `< 1.716 × 10^-19`
  (`< 2^-62.33`, i.e., `> 158.33` work-normalised bits at `Q = 2^96`). -/
theorem numericalSingleKey {S O X I V : Type} [Fintype S] {h m k : ℕ}
    {envSuite : EnvSuite}
    (g : Slices S O (2 ^ 20) 1 (2 ^ 96 + simOverhead 1 (2 ^ 20) (2 ^ 20)) k)
    (E : ConcreteProtocolExperiment g X envSuite false (2 ^ 20) (2 ^ 20) (2 ^ 20)
      (2 ^ 96 + simOverhead 1 (2 ^ 20) (2 ^ 20) +
        maxReductionOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20) (2 ^ 20)) (2 ^ 20))
    (B : Priv3TranscriptBridge (I := I) (V := V) (h := h) (m := m) (n := 2 ^ 20)
      (Q := 2 ^ 96) (k := k) E.actual E.simulated)
    (A : EnvelopeCryptoAssumptions envSuite) :
    singleKeyLoss (2 ^ 20) (2 ^ 96 + simOverhead 1 (2 ^ 20) (2 ^ 20)) < 84704 / 10 ^ 25 ∧
    |concreteRate E false - concreteRate E true| < 1716 / 10 ^ 22 := by
  have hsim : simOverhead 1 (2 ^ 20) (2 ^ 20) = 3293577217 := simOverhead_values.1
  have ht_le := envWorkCap_le_48.1
  have hloss : singleKeyLoss (2 ^ 20) (2 ^ 96 + simOverhead 1 (2 ^ 20) (2 ^ 20)) <
      84704 / 10 ^ 25 := by
    rw [hsim, exactSingleKeyLoss (by norm_num)]
    norm_num
  refine ⟨hloss, ?_⟩
  have hcomb := combinedSingleKey g E B A
  have hpriv := pin3PrivacyBound_96_zero_enclosure.2.1
  obtain ⟨he1, _, he3, he4⟩ := envelopeBounds_96 ht_le
  have hpow21 : (2 ^ 20 : ℕ) + 2 ^ 20 = 2 ^ 21 := by norm_num
  unfold concreteEnvelopeBound at hcomb
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, hpow21] at hcomb
  calc |concreteRate E false - concreteRate E true|
      ≤ singleKeyLoss (2 ^ 20) (2 ^ 96 + simOverhead 1 (2 ^ 20) (2 ^ 20)) +
          2 * (pin3PrivacyBound (2 ^ 20) (2 ^ 96) 0 0 +
            (xwingIndCcaBound (2 ^ 20) (2 ^ 20)
               (2 ^ 96 + simOverhead 1 (2 ^ 20) (2 ^ 20) +
                 maxReductionOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20) (2 ^ 20)) (2 ^ 20) +
             hkdfMultiPrfBound (2 ^ 21) (2 ^ 21)
               (2 ^ 96 + simOverhead 1 (2 ^ 20) (2 ^ 20) +
                 maxReductionOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20) (2 ^ 20)) +
             chachaPolyMultiAeadBound (2 ^ 21)
               (2 ^ 96 + simOverhead 1 (2 ^ 20) (2 ^ 20) +
                 maxReductionOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20) (2 ^ 20)) (2 ^ 20))) := hcomb
    _ < (84704 / 10 ^ 25 : ℝ) +
          2 * (620901 / 10 ^ 45 +
            (1000001 / (1000000 * (2 : ℝ) ^ 64) +
             1000001 / (1000000 * (2 : ℝ) ^ 65) +
             1 / (2 : ℝ) ^ 76)) := by gcongr
    _ < 1716 / 10 ^ 22 := by norm_num

/-- Same single-key V2 wallet operating point with recipient-identity hiding
enabled (`hideRecipients = true`, adding `XWingMultiIKCCA`):
total composed gap `< 2.801 × 10^-19` (`< 2^-61.63`, i.e., `> 157.63`
work-normalised bits at `Q = 2^96`). -/
theorem numericalSingleKeyHideRecipients {S O X I V : Type} [Fintype S] {h m k : ℕ}
    {envSuite : EnvSuite}
    (g : Slices S O (2 ^ 20) 1 (2 ^ 96 + simOverhead 1 (2 ^ 20) (2 ^ 20)) k)
    (E : ConcreteProtocolExperiment g X envSuite true (2 ^ 20) (2 ^ 20) (2 ^ 20)
      (2 ^ 96 + simOverhead 1 (2 ^ 20) (2 ^ 20) +
        maxReductionOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20) (2 ^ 20)) (2 ^ 20))
    (B : Priv3TranscriptBridge (I := I) (V := V) (h := h) (m := m) (n := 2 ^ 20)
      (Q := 2 ^ 96) (k := k) E.actual E.simulated)
    (A : EnvelopeCryptoAssumptions envSuite) :
    |concreteRate E false - concreteRate E true| < 2801 / 10 ^ 22 := by
  have hsim : simOverhead 1 (2 ^ 20) (2 ^ 20) = 3293577217 := simOverhead_values.1
  have ht_le := envWorkCap_le_48.1
  have hloss : singleKeyLoss (2 ^ 20) (2 ^ 96 + simOverhead 1 (2 ^ 20) (2 ^ 20)) <
      84704 / 10 ^ 25 := by
    rw [hsim, exactSingleKeyLoss (by norm_num)]
    norm_num
  have hcomb := combinedSingleKey g E B A
  have hpriv := pin3PrivacyBound_96_zero_enclosure.2.1
  obtain ⟨he1, he2, he3, he4⟩ := envelopeBounds_96 ht_le
  have hpow21 : (2 ^ 20 : ℕ) + 2 ^ 20 = 2 ^ 21 := by norm_num
  unfold concreteEnvelopeBound at hcomb
  simp only [↓reduceIte, hpow21] at hcomb
  calc |concreteRate E false - concreteRate E true|
      ≤ singleKeyLoss (2 ^ 20) (2 ^ 96 + simOverhead 1 (2 ^ 20) (2 ^ 20)) +
          2 * (pin3PrivacyBound (2 ^ 20) (2 ^ 96) 0 0 +
            (xwingIndCcaBound (2 ^ 20) (2 ^ 20)
               (2 ^ 96 + simOverhead 1 (2 ^ 20) (2 ^ 20) +
                 maxReductionOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20) (2 ^ 20)) (2 ^ 20) +
             xwingIkCcaBound (2 ^ 20) (2 ^ 20)
               (2 ^ 96 + simOverhead 1 (2 ^ 20) (2 ^ 20) +
                 maxReductionOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20) (2 ^ 20)) (2 ^ 20) +
             hkdfMultiPrfBound (2 ^ 21) (2 ^ 21)
               (2 ^ 96 + simOverhead 1 (2 ^ 20) (2 ^ 20) +
                 maxReductionOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20) (2 ^ 20)) +
             chachaPolyMultiAeadBound (2 ^ 21)
               (2 ^ 96 + simOverhead 1 (2 ^ 20) (2 ^ 20) +
                 maxReductionOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20) (2 ^ 20)) (2 ^ 20))) := hcomb
    _ < (84704 / 10 ^ 25 : ℝ) +
          2 * (620901 / 10 ^ 45 +
            (1000001 / (1000000 * (2 : ℝ) ^ 64) +
             1000001 / (1000000 * (2 : ℝ) ^ 64) +
             1000001 / (1000000 * (2 : ℝ) ^ 65) +
             1 / (2 : ℝ) ^ 76)) := by gcongr
    _ < 2801 / 10 ^ 22 := by norm_num

/-- Fresh-key (`a = 2^20`) numerical bound at the updated simulated overhead
`simOverhead (2^20) (2^20) (2^20) = 3,294,625,792`:
ideal-permutation D1 term `< 1.01644 × 10^-20` (`≈ 2^-66.415`), total composed
gap `< 1.733 × 10^-19` (`hideRecipients = false`). -/
theorem numericalFreshKey {S O X I V : Type} [Fintype S] {h m k : ℕ}
    {envSuite : EnvSuite}
    (g : Slices S O (2 ^ 20) (2 ^ 20) (2 ^ 96 + simOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20)) k)
    (E : ConcreteProtocolExperiment g X envSuite false (2 ^ 20) (2 ^ 20) (2 ^ 20)
      (2 ^ 96 + simOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20) +
        maxReductionOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20) (2 ^ 20)) (2 ^ 20))
    (B : Priv3TranscriptBridge (I := I) (V := V) (h := h) (m := m) (n := 2 ^ 20)
      (Q := 2 ^ 96) (k := k) E.actual E.simulated)
    (A : EnvelopeCryptoAssumptions envSuite) :
    loss (2 ^ 20) (2 ^ 96 + simOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20)) < 101644 / 10 ^ 25 ∧
    |concreteRate E false - concreteRate E true| < 1733 / 10 ^ 22 := by
  have hsim : simOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20) = 3294625792 := simOverhead_values.2.1
  have ht_le := envWorkCap_le_48.2
  have hloss : loss (2 ^ 20) (2 ^ 96 + simOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20)) <
      101644 / 10 ^ 25 := by
    rw [hsim, exactLoss (by norm_num)]
    norm_num
  refine ⟨hloss, ?_⟩
  have hcomb := combined g E B A
  have hpriv := pin3PrivacyBound_96_zero_enclosure.2.1
  obtain ⟨he1, _, he3, he4⟩ := envelopeBounds_96 ht_le
  have hpow21 : (2 ^ 20 : ℕ) + 2 ^ 20 = 2 ^ 21 := by norm_num
  unfold concreteEnvelopeBound at hcomb
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, hpow21] at hcomb
  change |concreteRate E false - concreteRate E true| ≤
    loss (2 ^ 20) (2 ^ 96 + simOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20)) + _ at hcomb
  calc |concreteRate E false - concreteRate E true|
      ≤ loss (2 ^ 20) (2 ^ 96 + simOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20)) +
          2 * (pin3PrivacyBound (2 ^ 20) (2 ^ 96) 0 0 +
            (xwingIndCcaBound (2 ^ 20) (2 ^ 20)
               (2 ^ 96 + simOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20) +
                 maxReductionOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20) (2 ^ 20)) (2 ^ 20) +
             hkdfMultiPrfBound (2 ^ 21) (2 ^ 21)
               (2 ^ 96 + simOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20) +
                 maxReductionOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20) (2 ^ 20)) +
             chachaPolyMultiAeadBound (2 ^ 21)
               (2 ^ 96 + simOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20) +
                 maxReductionOverhead (2 ^ 20) (2 ^ 20) (2 ^ 20) (2 ^ 20)) (2 ^ 20))) := hcomb
    _ < (101644 / 10 ^ 25 : ℝ) +
          2 * (620901 / 10 ^ 45 +
            (1000001 / (1000000 * (2 : ℝ) ^ 64) +
             1000001 / (1000000 * (2 : ℝ) ^ 65) +
             1 / (2 : ℝ) ^ 76)) := by gcongr
    _ < 1733 / 10 ^ 22 := by norm_num

#print axioms publicDistance
#print axioms singleSource
#print axioms simOverhead_breakdown
#print axioms simOverhead_values
#print axioms regime_through_127
#print axioms exactMultiAccountLoss
#print axioms exactSingleKeyLoss
#print axioms exactLoss
#print axioms envWorkCap_le_48
#print axioms numericalSingleKey
#print axioms numericalSingleKeyHideRecipients
#print axioms numericalFreshKey
end V2Model.FG.Unlink
