import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

set_option maxRecDepth 16384

namespace Pin3Fold

section Algebra

variable {R : Type*} [CommRing R]

/-- Single-bit multilinear equality factor: `1 - z` if `b` is even, `z` if `b` is odd. -/
def eqBit (z : R) (b : Nat) : R :=
  if b % 2 = 0 then 1 - z else z

/-- Multilinear equality weight for `n` coordinates (coordinate 0 = MSB `2^(n-1)`,
    coordinate `n - 1` = LSB `2^0`). -/
def eqWeight (n : Nat) (z : Nat → R) (row : Nat) : R :=
  ∏ c ∈ Finset.range n, eqBit (z c) (row / 2 ^ (n - 1 - c))

/-- Multilinear extension of `f : Nat → R` on `0 .. 2^n - 1` at point `z`. -/
def mle (n : Nat) (f : Nat → R) (z : Nat → R) : R :=
  ∑ row ∈ Finset.range (2 ^ n), eqWeight n z row * f row

/-- One folding step in the exact formula of `host_sumcheck.fold_lane`:
    `lo + r * (hi - lo)`. -/
def foldStep (r : R) (half : Nat) (t : Nat → R) (i : Nat) : R :=
  t i + r * (t (half + i) - t i)

lemma foldStep_eq (r : R) (half : Nat) (t : Nat → R) (i : Nat) :
    foldStep r half t i = (1 - r) * t i + r * t (half + i) := by
  unfold foldStep
  ring

/-- Folding the first `k` coordinates (top bits `0 .. k - 1`) of a length-`2^n` table
    by challenges `cs 0, ..., cs (k - 1)`. -/
def foldPrefix (n : Nat) (f : Nat → R) (cs : Nat → R) : Nat → Nat → R
  | 0, i => f i
  | k + 1, i => foldStep (cs k) (2 ^ (n - 1 - k)) (foldPrefix n f cs k) i

/-- Line-evaluation step in the exact formula of `host_sumcheck.line_values_lane`:
    `hi - (hi - lo) * s` when `flip = true`, `lo + (hi - lo) * s` when `flip = false`. -/
def lineStep (s : R) (flip : Bool) (half : Nat) (t : Nat → R) (i : Nat) : R :=
  let lo := t i
  let hi := t (half + i)
  let step := (hi - lo) * s
  if flip then hi - step else lo + step

lemma lineStep_false (s : R) (half : Nat) (t : Nat → R) (i : Nat) :
    lineStep s false half t i = foldStep s half t i := by
  unfold lineStep foldStep
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

lemma lineStep_true (s : R) (half : Nat) (t : Nat → R) (i : Nat) :
    lineStep s true half t i = foldStep (1 - s) half t i := by
  unfold lineStep foldStep
  simp only [↓reduceIte]
  ring

lemma eqBit_zero_of_bit (b a : Nat) :
    eqBit (if a % 2 = 0 then (0 : R) else 1) b = if b % 2 = a % 2 then 1 else 0 := by
  unfold eqBit
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]
    intro h; exact absurd h.symm ha
  · have heq : b % 2 = a % 2 := by omega
    simp [ha, hb, heq]

lemma eqWeight_congr {n : Nat} {z₁ z₂ : Nat → R} (h : ∀ c < n, z₁ c = z₂ c) (row : Nat) :
    eqWeight n z₁ row = eqWeight n z₂ row := by
  unfold eqWeight
  apply Finset.prod_congr rfl
  intro c hc
  rw [h c (Finset.mem_range.mp hc)]

lemma mle_congr {n : Nat} (f : Nat → R) {z₁ z₂ : Nat → R} (h : ∀ c < n, z₁ c = z₂ c) :
    mle n f z₁ = mle n f z₂ := by
  unfold mle
  apply Finset.sum_congr rfl
  intro row _
  rw [eqWeight_congr h row]

lemma eqWeight_succ (k : Nat) (z : Nat → R) (p b : Nat) (hb : b < 2) :
    eqWeight (k + 1) z (2 * p + b) = eqWeight k z p * eqBit (z k) b := by
  unfold eqWeight
  rw [Finset.prod_range_succ]
  congr 1
  · apply Finset.prod_congr rfl
    intro c hc
    have hck : c < k := Finset.mem_range.mp hc
    have hpow : 2 ^ (k + 1 - 1 - c) = 2 * 2 ^ (k - 1 - c) := by
      have hexp : k + 1 - 1 - c = (k - 1 - c) + 1 := by omega
      rw [hexp, pow_succ, mul_comm]
    have hdiv : (2 * p + b) / (2 * 2 ^ (k - 1 - c)) = p / 2 ^ (k - 1 - c) := by
      rw [← Nat.div_div_eq_div_mul]
      have h2 : (2 * p + b) / 2 = p := by omega
      rw [h2]
    rw [hpow, hdiv]
  · have hsub : k + 1 - 1 - k = 0 := by omega
    rw [hsub, pow_zero, Nat.div_one]
    unfold eqBit
    have hmod : (2 * p + b) % 2 = b % 2 := by omega
    rw [hmod]

lemma sum_range_two_mul (M : Nat) (g : Nat → R) :
    ∑ q ∈ Finset.range (2 * M), g q = ∑ p ∈ Finset.range M, (g (2 * p) + g (2 * p + 1)) := by
  induction M with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- Generic fold invariant over any commutative ring:
    after `k` fold steps, cell `i < 2^(n - k)` is the `eqWeight k cs`-weighted sum
    over all `2^k` prefixes `p` of `f (p * 2^(n - k) + i)`. -/
theorem foldPrefix_eq_sum (n : Nat) (f : Nat → R) (cs : Nat → R) :
    ∀ k ≤ n, ∀ i < 2 ^ (n - k),
      foldPrefix n f cs k i =
        ∑ p ∈ Finset.range (2 ^ k), eqWeight k cs p * f (p * 2 ^ (n - k) + i) := by
  intro k
  induction k with
  | zero =>
    intro _ i _
    simp [foldPrefix, eqWeight]
  | succ k ih =>
    intro hk i hi
    have hk' : k ≤ n := by omega
    set m := n - (k + 1) with hm_def
    have hnk : n - k = m + 1 := by omega
    have hn1k : n - 1 - k = m := by omega
    have hpow_nk : 2 ^ (n - k) = 2 * 2 ^ m := by rw [hnk, pow_succ, mul_comm]
    have hi_lo : i < 2 ^ (n - k) := by rw [hpow_nk]; omega
    have hi_hi : 2 ^ m + i < 2 ^ (n - k) := by rw [hpow_nk]; omega
    simp only [foldPrefix, hn1k]
    rw [foldStep_eq, ih hk' i hi_lo, ih hk' (2 ^ m + i) hi_hi]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hpow_k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    rw [hpow_k1, sum_range_two_mul]
    apply Finset.sum_congr rfl
    intro p _
    have hw0 := eqWeight_succ k cs p 0 (by omega)
    have hw1 := eqWeight_succ k cs p 1 (by omega)
    simp only [add_zero] at hw0
    rw [hw0, hw1]
    have hb0 : eqBit (cs k) 0 = 1 - cs k := by simp [eqBit]
    have hb1 : eqBit (cs k) 1 = cs k := by simp [eqBit]
    rw [hb0, hb1]
    have hidx0 : 2 * p * 2 ^ m + i = p * 2 ^ (n - k) + i := by
      rw [hpow_nk]; ring
    have hidx1 : (2 * p + 1) * 2 ^ m + i = p * 2 ^ (n - k) + (2 ^ m + i) := by
      rw [hpow_nk]; ring
    rw [hidx0, hidx1]
    ring

lemma eqWeight_split (n k : Nat) (hkn : k ≤ n) (z : Nat → R) (p r : Nat) (hr : r < 2 ^ (n - k)) :
    eqWeight n z (p * 2 ^ (n - k) + r) =
      eqWeight k z p *
        ∏ j ∈ Finset.range (n - k), eqBit (z (k + j)) (r / 2 ^ (n - k - 1 - j)) := by
  unfold eqWeight
  rw [show Finset.range n = Finset.range (k + (n - k)) by congr 1; omega, Finset.prod_range_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro c hc
    have hck : c < k := Finset.mem_range.mp hc
    have hexp : n - 1 - c = (n - k) + (k - 1 - c) := by omega
    rw [hexp, pow_add, ← Nat.div_div_eq_div_mul]
    have hpos : 0 < 2 ^ (n - k) := by positivity
    have hdiv : (p * 2 ^ (n - k) + r) / 2 ^ (n - k) = p := by
      rw [mul_comm p (2 ^ (n - k)), Nat.mul_add_div hpos, Nat.div_eq_of_lt hr, add_zero]
    rw [hdiv]
  · apply Finset.prod_congr rfl
    intro j hj
    have hjnk : j < n - k := Finset.mem_range.mp hj
    have hexp : n - 1 - (k + j) = n - k - 1 - j := by omega
    rw [hexp]
    have hdiv : (p * 2 ^ (n - k) + r) / 2 ^ (n - k - 1 - j) % 2 =
        r / 2 ^ (n - k - 1 - j) % 2 := by
      have hdvd : 2 ^ (n - k) = 2 ^ (n - k - 1 - j) * (2 * 2 ^ j) := by
        have h1 : n - k = (n - k - 1 - j) + (j + 1) := by omega
        calc 2 ^ (n - k) = 2 ^ ((n - k - 1 - j) + (j + 1)) := by congr 1
          _ = 2 ^ (n - k - 1 - j) * 2 ^ (j + 1) := by rw [pow_add]
          _ = 2 ^ (n - k - 1 - j) * (2 * 2 ^ j) := by rw [Nat.pow_succ]; ring
      have hmul : p * 2 ^ (n - k) = 2 ^ (n - k - 1 - j) * (2 * (p * 2 ^ j)) := by
        rw [hdvd]; ring
      have hpos : 0 < 2 ^ (n - k - 1 - j) := by positivity
      rw [hmul, Nat.mul_add_div hpos]
      omega
    unfold eqBit
    rw [hdiv]

lemma nat_eq_of_bits_eq :
    ∀ m a r : Nat, a < 2 ^ m → r < 2 ^ m →
      (∀ j < m, r / 2 ^ (m - 1 - j) % 2 = a / 2 ^ (m - 1 - j) % 2) → r = a := by
  intro m
  induction m with
  | zero =>
    intro a r ha hr _
    simp at ha hr
    omega
  | succ m ih =>
    intro a r ha hr hbits
    have hlow : r / 2 = a / 2 := by
      apply ih (a / 2) (r / 2) (by rw [pow_succ] at ha; omega) (by rw [pow_succ] at hr; omega)
      intro j hj
      have h := hbits j (by omega)
      have hexp : m + 1 - 1 - j = (m - 1 - j) + 1 := by omega
      rw [hexp, pow_succ, mul_comm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h
      exact h
    have hlsb : r % 2 = a % 2 := by
      have h := hbits m (by omega)
      have hexp : m + 1 - 1 - m = 0 := by omega
      simpa [hexp] using h
    omega

lemma prod_eqBit_boolean (m : Nat) (z : Nat → R) (a r : Nat)
    (ha : a < 2 ^ m) (hr : r < 2 ^ m)
    (hz : ∀ j < m, z j = if a / 2 ^ (m - 1 - j) % 2 = 0 then 0 else 1) :
    (∏ j ∈ Finset.range m, eqBit (z j) (r / 2 ^ (m - 1 - j))) = if r = a then 1 else 0 := by
  by_cases hra : r = a
  · subst hra
    simp only [↓reduceIte]
    apply Finset.prod_eq_one
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    rw [hz j hjm, eqBit_zero_of_bit]
    simp
  · simp only [hra, ↓reduceIte]
    have hne : ¬ ∀ j < m, r / 2 ^ (m - 1 - j) % 2 = a / 2 ^ (m - 1 - j) % 2 := by
      intro hall
      exact hra (nat_eq_of_bits_eq m a r ha hr hall)
    push Not at hne
    obtain ⟨j, hjm, hbit⟩ := hne
    apply Finset.prod_eq_zero (Finset.mem_range.mpr hjm)
    rw [hz j hjm, eqBit_zero_of_bit]
    simp [hbit]

lemma sum_range_mul_pow2 (A B : Nat) (g : Nat → R) :
    ∑ row ∈ Finset.range (A * B), g row =
      ∑ p ∈ Finset.range A, ∑ r ∈ Finset.range B, g (p * B + r) := by
  induction A with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- When `z` has boolean suffix `a < 2^(n - k)` on coordinates `k .. n - 1`,
    `mle n f z` collapses to the `2^k`-term sum over prefixes `p`. -/
theorem mle_boolean_suffix (n k : Nat) (hkn : k ≤ n) (f : Nat → R) (z : Nat → R) (a : Nat)
    (ha : a < 2 ^ (n - k))
    (hz : ∀ c, k ≤ c → c < n → z c = if a / 2 ^ (n - 1 - c) % 2 = 0 then 0 else 1) :
    mle n f z = ∑ p ∈ Finset.range (2 ^ k), eqWeight k z p * f (p * 2 ^ (n - k) + a) := by
  unfold mle
  have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [hpow, sum_range_mul_pow2]
  apply Finset.sum_congr rfl
  intro p _
  have hinner :
      ∑ r ∈ Finset.range (2 ^ (n - k)),
        eqWeight n z (p * 2 ^ (n - k) + r) * f (p * 2 ^ (n - k) + r) =
      ∑ r ∈ Finset.range (2 ^ (n - k)),
        if r = a then eqWeight k z p * f (p * 2 ^ (n - k) + r) else 0 := by
    apply Finset.sum_congr rfl
    intro r hr
    have hr' : r < 2 ^ (n - k) := Finset.mem_range.mp hr
    rw [eqWeight_split n k hkn z p r hr']
    have hprod := prod_eqBit_boolean (n - k) (fun j => z (k + j)) a r ha hr' (by
      intro j hj
      have hc := hz (k + j) (by omega) (by omega)
      have hexp : n - 1 - (k + j) = n - k - 1 - j := by omega
      simpa [hexp] using hc)
    rw [hprod]
    split_ifs <;> ring
  rw [hinner, Finset.sum_ite_eq' (Finset.range (2 ^ (n - k))) a]
  simp [Finset.mem_range.mpr ha]

/-- Main fold-to-MLE theorem: `foldPrefix n f cs k a = mle n f z` whenever `z` agrees with
    `cs` on `0 .. k - 1` and equals the boolean bits of `a` on `k .. n - 1`. -/
theorem foldPrefix_eq_mle (n k : Nat) (hkn : k ≤ n) (f : Nat → R) (cs z : Nat → R) (a : Nat)
    (ha : a < 2 ^ (n - k))
    (hpref : ∀ c < k, z c = cs c)
    (hsuff : ∀ c, k ≤ c → c < n → z c = if a / 2 ^ (n - 1 - c) % 2 = 0 then 0 else 1) :
    foldPrefix n f cs k a = mle n f z := by
  rw [foldPrefix_eq_sum n f cs k hkn a ha, mle_boolean_suffix n k hkn f z a ha hsuff]
  apply Finset.sum_congr rfl
  intro p _
  rw [eqWeight_congr hpref p]

/-- Sample point at `(round, s, a)`: coordinates `< round` are `cs c`, coordinate `round` is `s`,
    coordinates `round + 1 .. n - 1` are the boolean bits of `a`. -/
def samplePoint (n : Nat) (cs : Nat → R) (round : Nat) (s : R) (a : Nat) (c : Nat) : R :=
  if c < round then cs c
  else if c = round then s
  else if a / 2 ^ (n - 1 - c) % 2 = 0 then 0 else 1

/-- Sample-point form for `lineStep` with `flip = false` (plain table). -/
theorem lineStep_false_eq_mle (n round : Nat) (hr : round < n) (f cs : Nat → R) (s : R) (a : Nat)
    (ha : a < 2 ^ (n - 1 - round)) :
    lineStep s false (2 ^ (n - 1 - round)) (foldPrefix n f cs round) a =
      mle n f (samplePoint n cs round s a) := by
  let cs' : Nat → R := fun c => if c < round then cs c else s
  have hfp : foldPrefix n f cs' round = foldPrefix n f cs round := by
    have hgen : ∀ k ≤ round, ∀ i, foldPrefix n f cs' k i = foldPrefix n f cs k i := by
      intro k
      induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
        intro hk i
        simp only [foldPrefix, foldStep]
        have hck : cs' k = cs k := by simp [cs', show k < round by omega]
        rw [hck, ih (by omega), ih (by omega)]
    funext i
    exact hgen round (le_refl _) i
  rw [lineStep_false]
  have hstep : foldStep s (2 ^ (n - 1 - round)) (foldPrefix n f cs round) a =
      foldPrefix n f cs' (round + 1) a := by
    simp only [foldPrefix, hfp]
    have hcr : cs' round = s := by simp [cs']
    rw [hcr]
  rw [hstep]
  apply foldPrefix_eq_mle n (round + 1) (by omega) f cs' (samplePoint n cs round s a) a
  · have : n - (round + 1) = n - 1 - round := by omega
    rwa [this]
  · intro c hc
    by_cases hlt : c < round
    · simp [samplePoint, cs', hlt]
    · have heq : c = round := by omega
      simp [samplePoint, cs', heq]
  · intro c hlo hhi
    have hlt : ¬ c < round := by omega
    have hne : c ≠ round := by omega
    simp [samplePoint, hlt, hne]

/-- Sample-point form for `lineStep` with `flip = true` (flipped sample coordinate `1 - s`). -/
theorem lineStep_true_eq_mle (n round : Nat) (hr : round < n) (f cs : Nat → R) (s : R) (a : Nat)
    (ha : a < 2 ^ (n - 1 - round)) :
    lineStep s true (2 ^ (n - 1 - round)) (foldPrefix n f cs round) a =
      mle n f (samplePoint n cs round (1 - s) a) := by
  rw [lineStep_true, ← lineStep_false]
  exact lineStep_false_eq_mle n round hr f cs (1 - s) a ha

/-- Absorption point (statement point 2): coordinates 6 and 7 replaced by `1 - z c`. -/
def absorbedPoint (z : Nat → R) (c : Nat) : R :=
  if c = 6 ∨ c = 7 then 1 - z c else z c

/-- Flip mask used by `host_sumcheck.folded_round_values` for `n = 10`. -/
def absorbedFlips (round : Nat) : Nat :=
  (if round < 6 then 8 else 0) ||| (if round < 7 then 4 else 0)

lemma absorbedFlips_lt (round : Nat) (hr : round < 10) :
    absorbedFlips round < 2 ^ (9 - round) := by
  unfold absorbedFlips
  interval_cases round <;> decide

lemma xor_lt_pow2 {m a b : Nat} (ha : a < 2 ^ m) (hb : b < 2 ^ m) : a ^^^ b < 2 ^ m :=
  Nat.xor_lt_two_pow ha hb

lemma bit_xor_eq (a b k : Nat) :
    (a ^^^ b) / 2 ^ k % 2 = (a / 2 ^ k % 2 + b / 2 ^ k % 2) % 2 := by
  have h1 : ∀ x : Nat, (x / 2 ^ k % 2 = 1) ↔ x.testBit k = true := by
    intro x
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    simp
  have h2 : ∀ x : Nat, x / 2 ^ k % 2 = if x.testBit k then 1 else 0 := by
    intro x
    by_cases ht : x.testBit k = true
    · simp [ht, (h1 x).mpr ht]
    · have hf : x.testBit k = false := Bool.eq_false_iff.mpr ht
      have hne : x / 2 ^ k % 2 ≠ 1 := fun h => ht ((h1 x).mp h)
      have h0 : x / 2 ^ k % 2 = 0 := by omega
      simp [hf, h0]
  rw [h2 (a ^^^ b), h2 a, h2 b, Nat.testBit_xor]
  cases a.testBit k <;> cases b.testBit k <;> decide

/-- Exact absorption-table identity for `n = 10`, matching `Folded.fold`, `line_values`,
    `flips`, `flip_sample`, and `assignment ^ flips`. -/
theorem lineStep_absorbed_eq_mle (round : Nat) (hr : round < 10) (f cs : Nat → R) (s : R) (a : Nat)
    (ha : a < 2 ^ (9 - round)) :
    lineStep s (decide (round = 6 ∨ round = 7)) (2 ^ (9 - round))
      (foldPrefix 10 f (absorbedPoint cs) round) (a ^^^ absorbedFlips round) =
      mle 10 f (absorbedPoint (samplePoint 10 cs round s a)) := by
  have ha' : a ^^^ absorbedFlips round < 2 ^ (9 - round) :=
    xor_lt_pow2 ha (absorbedFlips_lt round hr)
  by_cases hflip : round = 6 ∨ round = 7
  · simp only [hflip, decide_true]
    rw [lineStep_true_eq_mle 10 round hr f (absorbedPoint cs) s (a ^^^ absorbedFlips round) ha']
    apply mle_congr
    intro c hc
    by_cases hlt : c < round
    · simp [samplePoint, absorbedPoint, hlt]
    · by_cases heq : c = round
      · subst heq
        simp [samplePoint, absorbedPoint, hflip]
      · have hgt : round < c := by omega
        simp only [samplePoint, hlt, heq, ↓reduceIte, absorbedPoint]
        have hfl : (absorbedFlips round) / 2 ^ (9 - c) % 2 = if c = 6 ∨ c = 7 then 1 else 0 := by
          unfold absorbedFlips
          rcases hflip with rfl | rfl <;> (interval_cases c <;> decide)
        rw [bit_xor_eq, hfl]
        by_cases hc67 : c = 6 ∨ c = 7
        · simp only [hc67, ↓reduceIte]
          by_cases hb : a / 2 ^ (9 - c) % 2 = 0
          · simp [hb]
          · have hb1 : a / 2 ^ (9 - c) % 2 = 1 := by omega
            simp [hb1]
        · simp only [hc67, ↓reduceIte, add_zero, Nat.mod_mod]
  · simp only [hflip, decide_false]
    rw [lineStep_false_eq_mle 10 round hr f (absorbedPoint cs) s (a ^^^ absorbedFlips round) ha']
    apply mle_congr
    intro c hc
    by_cases hlt : c < round
    · simp [samplePoint, absorbedPoint, hlt]
    · by_cases heq : c = round
      · subst heq
        simp [samplePoint, absorbedPoint, hflip]
      · have hgt : round < c := by omega
        simp only [samplePoint, hlt, heq, ↓reduceIte, absorbedPoint]
        have hfl : (absorbedFlips round) / 2 ^ (9 - c) % 2 = if c = 6 ∨ c = 7 then 1 else 0 := by
          unfold absorbedFlips
          interval_cases round <;> (try exact absurd (Or.inl rfl) hflip) <;>
            (try exact absurd (Or.inr rfl) hflip) <;> (interval_cases c <;> decide)
        rw [bit_xor_eq, hfl]
        by_cases hc67 : c = 6 ∨ c = 7
        · simp only [hc67, ↓reduceIte]
          by_cases hb : a / 2 ^ (9 - c) % 2 = 0
          · simp [hb]
          · have hb1 : a / 2 ^ (9 - c) % 2 = 1 := by omega
            simp [hb1]
        · simp only [hc67, ↓reduceIte, add_zero, Nat.mod_mod]

/-- Carry value at step `d` (counting from coordinate `n - 1` downwards) in
    `state_only_statement_points`. -/
def succCarry (n : Nat) (z : Nat → R) : Nat → R
  | 0 => 1
  | d + 1 => z (n - 1 - d) * succCarry n z d

/-- Successor point (statement point 1) of `state_only_statement_points`. -/
def succPoint (n : Nat) (z : Nat → R) (c : Nat) : R :=
  if c < n then
    let bit := z c
    let carry := succCarry n z (n - 1 - c)
    let bc := bit * carry
    bit + carry - (bc + bc)
  else z c

lemma succCarry_boolean_suffix (n m : Nat) (hmn : m ≤ n) (z : Nat → R) (a : Nat)
    (hz : ∀ d < m, z (n - 1 - d) = if a / 2 ^ d % 2 = 0 then 0 else 1) :
    ∀ d ≤ m, succCarry n z d = if a % 2 ^ d = 2 ^ d - 1 then (1 : R) else 0 := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [succCarry, pow_zero, Nat.mod_one, Nat.sub_self, ↓reduceIte]
  | succ d ih =>
    intro hdm
    simp only [succCarry]
    rw [hz d (by omega), ih (by omega)]
    have hsplit : a % 2 ^ (d + 1) = a % 2 ^ d + (a / 2 ^ d % 2) * 2 ^ d := by
      have hdiv := Nat.div_add_mod (a % 2 ^ (d + 1)) (2 ^ d)
      have h1 : a % 2 ^ (d + 1) % 2 ^ d = a % 2 ^ d :=
        Nat.mod_mod_of_dvd a (pow_dvd_pow 2 (Nat.le_succ d))
      have h2 : a % 2 ^ (d + 1) / 2 ^ d = a / 2 ^ d % 2 := by
        rw [pow_succ, mul_comm, Nat.mod_mul_left_div_self]
      rw [h1, h2, mul_comm] at hdiv
      omega
    have hpos_d : 0 < 2 ^ d := by positivity
    have hlt_d : a % 2 ^ d < 2 ^ d := Nat.mod_lt a hpos_d
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
    by_cases hb : a / 2 ^ d % 2 = 0 <;> by_cases hlow : a % 2 ^ d = 2 ^ d - 1
    · simp only [hb, hlow, ↓reduceIte, zero_mul]
      rw [hb, zero_mul, add_zero] at hsplit
      have : a % 2 ^ (d + 1) ≠ 2 ^ (d + 1) - 1 := by omega
      simp [this]
    · simp only [hb, hlow, ↓reduceIte, mul_zero]
      rw [hb, zero_mul, add_zero] at hsplit
      have : a % 2 ^ (d + 1) ≠ 2 ^ (d + 1) - 1 := by omega
      simp [this]
    · have hb1 : a / 2 ^ d % 2 = 1 := by omega
      simp only [hb, hlow, ↓reduceIte, mul_one]
      rw [hb1, one_mul] at hsplit
      have : a % 2 ^ (d + 1) = 2 ^ (d + 1) - 1 := by omega
      simp [this]
    · have hb1 : a / 2 ^ d % 2 = 1 := by omega
      simp only [hb, hlow, ↓reduceIte, mul_zero]
      rw [hb1, one_mul] at hsplit
      have : a % 2 ^ (d + 1) ≠ 2 ^ (d + 1) - 1 := by omega
      simp [this]

lemma succCarry_zero_above (n : Nat) (z : Nat → R) (m : Nat)
    (hm : succCarry n z m = 0) : ∀ d ≥ m, succCarry n z d = 0 := by
  intro d hd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction k with
  | zero => simpa using hm
  | succ k ih =>
    rw [← Nat.add_assoc, succCarry, ih (by omega), mul_zero]

/-- When `a + 1 < 2^(n - 1 - round)`, the binary carry stays inside the suffix, so
    `succPoint n (samplePoint n cs round s a) = samplePoint n cs round s (a + 1)` on `0 .. n - 1`. -/
theorem succPoint_samplePoint_lt (n round : Nat) (hr : round < n) (cs : Nat → R) (s : R) (a : Nat)
    (ha : a + 1 < 2 ^ (n - 1 - round)) :
    ∀ c < n, succPoint n (samplePoint n cs round s a) c =
      samplePoint n cs round s (a + 1) c := by
  set m := n - 1 - round with hm_def
  have hmn : m ≤ n := by omega
  have hz : ∀ d < m,
      samplePoint n cs round s a (n - 1 - d) = if a / 2 ^ d % 2 = 0 then 0 else 1 := by
    intro d hd
    have hlt : ¬ (n - 1 - d) < round := by omega
    have hne : n - 1 - d ≠ round := by omega
    have hexp : n - 1 - (n - 1 - d) = d := by omega
    simp [samplePoint, hlt, hne, hexp]
  have hcarry := succCarry_boolean_suffix n m hmn (samplePoint n cs round s a) a hz
  have hcarry_m : succCarry n (samplePoint n cs round s a) m = 0 := by
    rw [hcarry m (le_refl _)]
    have hmod : a % 2 ^ m = a := Nat.mod_eq_of_lt (by omega)
    have hne : a ≠ 2 ^ m - 1 := by omega
    simp [hmod, hne]
  intro c hc
  unfold succPoint
  simp only [hc, ↓reduceIte]
  by_cases hcsuff : round < c
  · set d := n - 1 - c with hd_def
    have hdm : d < m := by omega
    have hc_eq : c = n - 1 - d := by omega
    have hlt : ¬ c < round := by omega
    have hne : c ≠ round := by omega
    have hzc : samplePoint n cs round s a c = if a / 2 ^ d % 2 = 0 then 0 else 1 := by
      rw [hc_eq]; exact hz d hdm
    have hzc1 : samplePoint n cs round s (a + 1) c = if (a + 1) / 2 ^ d % 2 = 0 then 0 else 1 := by
      simp [samplePoint, hlt, hne, hd_def]
    rw [hzc, hzc1, hcarry d (by omega)]
    have hdiv_succ : (a + 1) / 2 ^ d = a / 2 ^ d + if a % 2 ^ d = 2 ^ d - 1 then 1 else 0 := by
      have hpos_d : 0 < 2 ^ d := by positivity
      have hda := Nat.div_add_mod a (2 ^ d)
      have hmod_lt : a % 2 ^ d < 2 ^ d := Nat.mod_lt a hpos_d
      by_cases hmax : a % 2 ^ d = 2 ^ d - 1
      · simp only [hmax, ↓reduceIte]
        have h1 : a + 1 = 2 ^ d * (a / 2 ^ d + 1) := by rw [Nat.mul_add, mul_one]; omega
        rw [h1, Nat.mul_div_right _ hpos_d]
      · simp only [hmax, ↓reduceIte, add_zero]
        have h1 : a + 1 = 2 ^ d * (a / 2 ^ d) + (a % 2 ^ d + 1) := by omega
        have hlt1 : a % 2 ^ d + 1 < 2 ^ d := by omega
        rw [h1, Nat.mul_add_div hpos_d, Nat.div_eq_of_lt hlt1, add_zero]
    rw [hdiv_succ]
    by_cases hmax : a % 2 ^ d = 2 ^ d - 1 <;> by_cases hb : a / 2 ^ d % 2 = 0
    · have hmod1 : (a / 2 ^ d + 1) % 2 ≠ 0 := by omega
      simp [hmax, hb, hmod1]
    · have hmod0 : (a / 2 ^ d + 1) % 2 = 0 := by omega
      simp [hmax, hb, hmod0]
    · simp [hmax, hb]
    · simp [hmax, hb]
  · have hge : m ≤ n - 1 - c := by omega
    rw [succCarry_zero_above n (samplePoint n cs round s a) m hcarry_m (n - 1 - c) hge]
    have hsame : samplePoint n cs round s a c = samplePoint n cs round s (a + 1) c := by
      unfold samplePoint
      by_cases hlt : c < round
      · simp [hlt]
      · have heq : c = round := by omega
        simp [hlt, heq]
    rw [hsame]
    ring

/-- Therefore for `a + 1 < 2^(n - 1 - round)`, reading the folded plain line at `a + 1`
    gives the exact MLE at the successor point `succPoint n (samplePoint n cs round s a)`. -/
theorem lineStep_succ_eq_mle (n round : Nat) (hr : round < n) (f cs : Nat → R) (s : R) (a : Nat)
    (ha : a + 1 < 2 ^ (n - 1 - round)) :
    lineStep s false (2 ^ (n - 1 - round)) (foldPrefix n f cs round) (a + 1) =
      mle n f (succPoint n (samplePoint n cs round s a)) := by
  rw [lineStep_false_eq_mle n round hr f cs s (a + 1) ha]
  apply mle_congr
  intro c hc
  exact (succPoint_samplePoint_lt n round hr cs s a ha c hc).symm

/-- Weight expansion step of `host_sumcheck.expand_weights`. -/
def expandWeights (w : Nat → R) (coord : R) (idx : Nat) : R :=
  let base := w (idx / 2)
  let high := base * coord
  if idx % 2 = 0 then base - high else high

/-- Prefix weights of `host_sumcheck.prefix_weights`. -/
def prefixWeights (q : Nat → R) : Nat → Nat → R
  | 0, _ => 1
  | c + 1, idx => expandWeights (prefixWeights q c) (q c) idx

theorem prefixWeights_eq_eqWeight (q : Nat → R) :
    ∀ k p, p < 2 ^ k → prefixWeights q k p = eqWeight k q p := by
  intro k
  induction k with
  | zero =>
    intro p _
    simp [prefixWeights, eqWeight]
  | succ k ih =>
    intro p hp
    have hdiv : p / 2 < 2 ^ k := by rw [pow_succ] at hp; omega
    have hmod : p % 2 < 2 := Nat.mod_lt p (by omega)
    have hp_eq : p = 2 * (p / 2) + p % 2 := (Nat.div_add_mod p 2).symm
    conv_rhs => rw [hp_eq, eqWeight_succ k q (p / 2) (p % 2) hmod]
    simp only [prefixWeights, expandWeights, ih (p / 2) hdiv]
    unfold eqBit
    by_cases hb : p % 2 = 0
    · simp [hb]; ring
    · have hb1 : p % 2 = 1 := by omega
      simp [hb1]

/-- Exact `carried_claims` / `weighted_column_sum` identity:
    summing `prefixWeights q prefix_len p * f (p * 2^trailing + suffix)` over `p < 2^prefix_len`
    equals `mle n f q` when `q` has boolean suffix `suffix` on the last `trailing` coordinates. -/
theorem weighted_column_sum_eq_mle (n prefix_len trailing : Nat) (hsum : prefix_len + trailing = n)
    (f q : Nat → R) (suffix : Nat) (hsuf_lt : suffix < 2 ^ trailing)
    (hsuf : ∀ c, prefix_len ≤ c → c < n →
      q c = if suffix / 2 ^ (n - 1 - c) % 2 = 0 then 0 else 1) :
    (∑ p ∈ Finset.range (2 ^ prefix_len),
      prefixWeights q prefix_len p * f (p * 2 ^ trailing + suffix)) = mle n f q := by
  have htr : n - prefix_len = trailing := by omega
  rw [mle_boolean_suffix n prefix_len (by omega) f q suffix (by rwa [htr]) hsuf]
  apply Finset.sum_congr rfl
  intro p hp
  rw [prefixWeights_eq_eqWeight q prefix_len p (Finset.mem_range.mp hp), htr]

/-- Abstract round-sum equivalence for `n = 10` over any commutative ring `R` and any
    composition function `compose : (Fin 3 → Fin 29 → R) → (Nat → R) → R`:
    the round sample sum computed from the folded tables equals the round sample sum
    computed from `mle 10 (columns l)` at the three statement points. -/
theorem folded_round_sample_sum_eq
    (round : Nat) (hr : round < 10)
    (columns : Fin 29 → Nat → R) (cs : Nat → R) (s : R)
    (compose : (Fin 3 → Fin 29 → R) → (Nat → R) → R) :
    (∑ a ∈ Finset.range (2 ^ (9 - round)),
      let pt := samplePoint 10 cs round s a
      let claims : Fin 3 → Fin 29 → R := fun j l =>
        match j with
        | ⟨0, _⟩ => lineStep s false (2 ^ (9 - round)) (foldPrefix 10 (columns l) cs round) a
        | ⟨1, _⟩ =>
          if a + 1 < 2 ^ (9 - round) then
            lineStep s false (2 ^ (9 - round)) (foldPrefix 10 (columns l) cs round) (a + 1)
          else
            mle 10 (columns l) (succPoint 10 pt)
        | ⟨2, _⟩ =>
          lineStep s (decide (round = 6 ∨ round = 7)) (2 ^ (9 - round))
            (foldPrefix 10 (columns l) (absorbedPoint cs) round) (a ^^^ absorbedFlips round)
      compose claims pt) =
    (∑ a ∈ Finset.range (2 ^ (9 - round)),
      let pt := samplePoint 10 cs round s a
      let claims : Fin 3 → Fin 29 → R := fun j l =>
        match j with
        | ⟨0, _⟩ => mle 10 (columns l) pt
        | ⟨1, _⟩ => mle 10 (columns l) (succPoint 10 pt)
        | ⟨2, _⟩ => mle 10 (columns l) (absorbedPoint pt)
      compose claims pt) := by
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a < 2 ^ (9 - round) := Finset.mem_range.mp ha
  dsimp only
  apply congrArg (fun c => compose c (samplePoint 10 cs round s a))
  funext j l
  rcases j with ⟨j, hj⟩
  interval_cases j
  · exact lineStep_false_eq_mle 10 round hr (columns l) cs s a ha'
  · dsimp only
    split_ifs with hlt
    · exact lineStep_succ_eq_mle 10 round hr (columns l) cs s a hlt
    · rfl
  · exact lineStep_absorbed_eq_mle round hr (columns l) cs s a ha'

end Algebra

#print axioms foldPrefix_eq_mle
#print axioms lineStep_false_eq_mle
#print axioms lineStep_absorbed_eq_mle
#print axioms lineStep_succ_eq_mle
#print axioms weighted_column_sum_eq_mle
#print axioms folded_round_sample_sum_eq

end Pin3Fold
