import R2LPAllArith

/-!
# FixKeysArith — Exact Rational Bounds for `upload.rs` ROM Game-Hop

Proves with exact rational arithmetic (`ℚ`, zero floating-point approximation) that:
1. For `n ≤ 2^20`, the per-query `create_with_seed` factor `(8 * n) / 2^192` is at most `1 / 2^169`
   (69 bits below `1 / 2^100`), and the collision + duplicate-key refusal terms are at most
   `n / 2^166`.
2. Even charging EVERY oracle query of `ManySpend.CampOwn.phase q k n p` (requester `q`, verifier
   `1111 * k`, own-prover `56846432 * p`, honest prover `28423216 * n`), the entire `upload.rs`
   game-hop error `uploadKeysExtra (phase q k n p) n` is at most `(q + k + n + p) / 2^142` (42 bits
   below `(q + k + n + p) / 2^100`).
3. Adding `uploadKeysExtra (phase q k n p) n` to the unrounded `privacy_many_payments_emitted_rust`
   bound (`ManySpend.Arithmetic.manyPaymentBound + n * allSlotsCallExtra`) STILL satisfies the exact
   headline bound `((q + k + n + p : Nat) : ℚ) / 2^100` for all `q, k, p`, `1 ≤ n ≤ 2^20`,
   `L ≤ 2^80` (`arithmetic_allSlots_with_uploadKeys`).
4. For the redirect theorem (`b.calls ≤ 2^20`), `uploadKeysExtra` on
   `Q_cws ≤ b.work + 1111 * b.submissions + 28423216 * b.calls` is at most
   `(b.work + b.submissions + b.calls) / 2^143` (`redirect_uploadKeys_extra_le`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace PTOP.R2L.FixKeys

open ManySpend.CampOwn ManySpend.Quick.AllSlots

/-- Exact rational game-hop error envelope for `upload.rs`:
`(Q_cws * (8 * n)) / 2^192 + (Nat.choose (8 * n) 2) / 2^192 + (28 * n) / 2^256`. -/
def uploadKeysExtra (Q_cws : ℚ) (n : Nat) : ℚ :=
  Q_cws * (8 * (n : ℚ)) / (2 : ℚ) ^ 192 +
  (Nat.choose (8 * n) 2 : ℚ) / (2 : ℚ) ^ 192 +
  (28 * (n : ℚ)) / (2 : ℚ) ^ 256

theorem choose_two_cast_le (m : Nat) :
    (Nat.choose m 2 : ℚ) ≤ (m : ℚ) * (m : ℚ) / 2 := by
  rw [Nat.choose_two_right]
  have h1 : m * (m - 1) / 2 * 2 ≤ m * (m - 1) := Nat.div_mul_le_self _ 2
  have h2 : m * (m - 1) ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)
  have h3 : (m * (m - 1) / 2 : Nat) * 2 ≤ m * m := h1.trans h2
  have hq : ((m * (m - 1) / 2 : Nat) : ℚ) * 2 ≤ (m : ℚ) * (m : ℚ) := by
    exact_mod_cast h3
  linarith

theorem choose_8n_two_le (n : Nat) :
    (Nat.choose (8 * n) 2 : ℚ) ≤ 32 * (n : ℚ) * (n : ℚ) := by
  have h := choose_two_cast_le (8 * n)
  push_cast at h
  linarith

/-- Per-query factor bound: for `n ≤ 2^20`, `(8 * n) / 2^192 ≤ 1 / 2^169` (69 bits below `2^-100`). -/
theorem uploadKeys_per_query_le (n : Nat) (hn : n ≤ 2 ^ 20) :
    (8 * (n : ℚ)) / (2 : ℚ) ^ 192 ≤ 1 / (2 : ℚ) ^ 169 := by
  have hnq : (n : ℚ) ≤ 2 ^ 20 := by exact_mod_cast hn
  norm_num
  linarith

/-- Collision + duplicate-key refusal bound: for `n ≤ 2^20`,
`Nat.choose (8 * n) 2 / 2^192 + 28 * n / 2^256 ≤ n / 2^166`. -/
theorem uploadKeys_collisions_le (n : Nat) (hn : n ≤ 2 ^ 20) :
    (Nat.choose (8 * n) 2 : ℚ) / (2 : ℚ) ^ 192 + (28 * (n : ℚ)) / (2 : ℚ) ^ 256 ≤
      (n : ℚ) / (2 : ℚ) ^ 166 := by
  have hnq : (n : ℚ) ≤ 2 ^ 20 := by exact_mod_cast hn
  have hnn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have hc := choose_8n_two_le n
  have hsq : (n : ℚ) * (n : ℚ) ≤ (2 ^ 20 : ℚ) * (n : ℚ) :=
    mul_le_mul_of_nonneg_right hnq hnn
  have hc' : (Nat.choose (8 * n) 2 : ℚ) ≤ 32 * (2 ^ 20 : ℚ) * (n : ℚ) := by linarith
  have hdiv : (Nat.choose (8 * n) 2 : ℚ) / (2 : ℚ) ^ 192 ≤
      32 * (2 ^ 20 : ℚ) * (n : ℚ) / (2 : ℚ) ^ 192 :=
    div_le_div_of_nonneg_right hc' (by positivity)
  norm_num at hdiv ⊢
  linarith

/-- Total `upload.rs` game-hop error at `Q_cws ≤ phase q k n p` is at most `(q+k+n+p) / 2^142`. -/
theorem uploadKeysExtra_phase_le (q k n p : Nat) (hn : n ≤ 2 ^ 20) :
    uploadKeysExtra (ManySpend.CampOwn.phase q k n p : ℚ) n ≤
      ((q + k + n + p : Nat) : ℚ) / (2 : ℚ) ^ 142 := by
  unfold uploadKeysExtra
  have hphase := ManySpend.Quick.AllSlots.phase_cast_eq q k n p
  have hnq : (n : ℚ) ≤ 2 ^ 20 := by exact_mod_cast hn
  have hB0 : (0 : ℚ) ≤ ManySpend.CampOwn.phase q k n p := Nat.cast_nonneg _
  have hB : (ManySpend.CampOwn.phase q k n p : ℚ) ≤ 56846432 * ((q + k + n + p : Nat) : ℚ) := by
    rw [hphase]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℚ) q, Nat.cast_nonneg (α := ℚ) k,
      Nat.cast_nonneg (α := ℚ) n, Nat.cast_nonneg (α := ℚ) p]
  have hqterm :
      (ManySpend.CampOwn.phase q k n p : ℚ) * (8 * (n : ℚ)) / (2 : ℚ) ^ 192 ≤
        56846432 * ((q + k + n + p : Nat) : ℚ) * (8 * (2 ^ 20 : ℚ)) / (2 : ℚ) ^ 192 := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul hB (by linarith) (by positivity) (by positivity)
  have hcoll := uploadKeys_collisions_le n hn
  have hnW : (n : ℚ) ≤ ((q + k + n + p : Nat) : ℚ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℚ) q, Nat.cast_nonneg (α := ℚ) k, Nat.cast_nonneg (α := ℚ) p]
  have hW0 : (0 : ℚ) ≤ ((q + k + n + p : Nat) : ℚ) := Nat.cast_nonneg _
  norm_num at hqterm hcoll ⊢
  linarith

/-- Symbolic envelope combining `ManySpend.CampOwn.bound`, `n * allSlotsCallExtra B`, AND
`uploadKeysExtra B n` inside the exact headline `W / 2^100`. -/
theorem bound_plus_extra_plus_uploadKeys_le (n s B T L W : ℚ) (nNat : Nat)
    (hnEq : (nNat : ℚ) = n)
    (hn0 : 0 ≤ n) (hn : n ≤ 2 ^ 20) (hs0 : 0 ≤ s) (hs : s ≤ n)
    (hL0 : 0 ≤ L) (hL : L ≤ 2 ^ 80)
    (hW : n ≤ W) (hW1 : 1 ≤ W) (hB0 : 0 ≤ B) (hB : B ≤ 56854112 * W)
    (hT0 : 0 ≤ T) (hT : T ≤ 56855550 * W) :
    ManySpend.CampOwn.bound n s B T L + n * allSlotsCallExtra B + uploadKeysExtra B nNat ≤
      W / 2 ^ 100 := by
  let p : ℚ := 1 / 2 ^ 186 + 107080 / 2 ^ 256
  let c : ℚ := 28676024 / 2 ^ 256
  have hp : 0 ≤ p := by norm_num [p]
  have hc : 0 ≤ c := by norm_num [c]
  have hW0 : 0 ≤ W := by linarith
  have hscap : s ≤ 2 ^ 20 := hs.trans hn
  have hkey : n * s ≤ W * (2 ^ 20) := mul_le_mul hW hscap hs0 hW0
  have hinit : n * L ≤ W * (2 ^ 80) := mul_le_mul hW hL hL0 hW0
  have hnn : n * n ≤ (2 ^ 20 : ℚ) * (2 ^ 20) := mul_le_mul hn hn hn0 (by norm_num)
  have ht : T * p + c ≤ W * (56855550 * p + c) := by
    have a := mul_le_mul_of_nonneg_right hT hp
    have b := mul_le_mul_of_nonneg_right hW1 hc
    nlinarith
  have hprog : (n * n) * (T * p + c) ≤ ((2 ^ 20 : ℚ) * (2 ^ 20)) * (W * (56855550 * p + c)) :=
    mul_le_mul hnn ht (by positivity) (by norm_num)
  have hnB : n * B ≤ (2 ^ 20 : ℚ) * (56854112 * W) :=
    mul_le_mul hn hB hB0 (by positivity)
  have hnNat_le : nNat ≤ 2 ^ 20 := by
    have : (nNat : ℚ) ≤ ((2 ^ 20 : Nat) : ℚ) := by rw [hnEq]; norm_num; exact hn
    exact_mod_cast this
  have hcoll := uploadKeys_collisions_le nNat hnNat_le
  rw [hnEq] at hcoll
  have hupQ : B * (8 * n) / (2 : ℚ) ^ 192 = 8 * (n * B) / (2 : ℚ) ^ 192 := by ring
  have localHalf :
      (n * B / 2 ^ 186 + (n * B + 1256 * n) / 2 ^ 159 + n / 2 ^ 108 + n / 2 ^ 200 + 56 * n / 2 ^ 190) +
      (n * B / 2 ^ 186 + 1256 * n / 2 ^ 159 + n / 2 ^ 108 + n / 2 ^ 200 + 56 * n / 2 ^ 190) +
      (8 * (n * B) / 2 ^ 192 + n / 2 ^ 166) ≤ W / 2 ^ 101 := by
    norm_num at hnB ⊢
    linarith
  have numeric : 384 * (2 ^ 20 : ℚ) / 2 ^ 190 + 96 * (2 ^ 80 : ℚ) / 2 ^ 190 +
      3 * (2 ^ 20) * (2 ^ 20) * (56855550 * p + c) ≤ 1 / 2 ^ 101 := by
    norm_num [p, c]
  have scaled := mul_le_mul_of_nonneg_left numeric hW0
  have hk := mul_le_mul_of_nonneg_left hkey (show (0 : ℚ) ≤ 384 / 2 ^ 190 by norm_num)
  have hi := mul_le_mul_of_nonneg_left hinit (show (0 : ℚ) ≤ 96 / 2 ^ 190 by norm_num)
  have hg := mul_le_mul_of_nonneg_left hprog (show (0 : ℚ) ≤ 3 by norm_num)
  have reuseHalf : 384 * n * s / 2 ^ 190 + 96 * n * L / 2 ^ 190 + 3 * n * n * (T * p + c) ≤ W / 2 ^ 101 := by
    nlinarith
  unfold ManySpend.CampOwn.bound allSlotsCallExtra uploadKeysExtra
  rw [hnEq, hupQ]
  linarith

/-- **Headline Exact-Rational Arithmetic Theorem**:
`(unrounded manyPaymentBound) + n * allSlotsCallExtra (phase q k n p) + uploadKeysExtra (phase q k n p) n`
`≤ ((q + k + n + p : Nat) : ℚ) / 2^100`
for ALL `q, k, p`, `1 ≤ n ≤ 2^20`, `L ≤ 2^80`. The `(q + k + n + p) / 2^100` headline STANDS! -/
theorem arithmetic_allSlots_with_uploadKeys (q k n p L : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2 ^ 20) (hL : L ≤ 2 ^ 80) :
    ManySpend.Arithmetic.manyPaymentBound n n PTOP.CallLawPivot.K (L + L)
      (ManySpend.CampOwn.phase q k n p) (ManySpend.CampOwn.phase q k n p) 0
      ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
      (ManySpend.CampOwn.footprintT 1111 ManySpend.Capacity.providerReadCap p
        (ManySpend.CampOwn.budget ManySpend.Capacity.providerReadCap q k n p)) +
      (n : ℚ) * allSlotsCallExtra (ManySpend.CampOwn.phase q k n p : ℚ) +
      uploadKeysExtra (ManySpend.CampOwn.phase q k n p : ℚ) n ≤
      ((q + k + n + p : Nat) : ℚ) / 2 ^ 100 := by
  rw [ManySpend.CampOwn.exact_bound, phase_cast_eq]
  change ManySpend.CampOwn.bound _ _ _ _ _ + _ + _ ≤ (ManySpend.CampOwn.work q k n p : ℚ) / 2 ^ 100
  have hW : (n : ℚ) ≤ ManySpend.CampOwn.work q k n p := by
    exact_mod_cast (show n ≤ ManySpend.CampOwn.work q k n p by unfold ManySpend.CampOwn.work; omega)
  have hW1 : (1 : ℚ) ≤ ManySpend.CampOwn.work q k n p :=
    (by exact_mod_cast hn1 : (1 : ℚ) ≤ n).trans hW
  apply bound_plus_extra_plus_uploadKeys_le _ _ _ _ _ _ n rfl
    (Nat.cast_nonneg _) (by exact_mod_cast hn)
    (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n 1)
    (Nat.cast_nonneg _) (by exact_mod_cast hL) hW hW1 (by positivity)
  · unfold ManySpend.CampOwn.work; push_cast
    nlinarith [Nat.cast_nonneg (α := ℚ) q, Nat.cast_nonneg (α := ℚ) k,
      Nat.cast_nonneg (α := ℚ) n, Nat.cast_nonneg (α := ℚ) p]
  · positivity
  · unfold ManySpend.CampOwn.work; push_cast
    nlinarith [Nat.cast_nonneg (α := ℚ) q, Nat.cast_nonneg (α := ℚ) k,
      Nat.cast_nonneg (α := ℚ) n, Nat.cast_nonneg (α := ℚ) p,
      show (1 : ℚ) ≤ n by exact_mod_cast hn1]

/-- Exact rational bound for the redirect theorem (`AspisRREmit*`, `calls ≤ 2^20`):
charging every query in `Q_tot = work + 1111 * submissions + 28423216 * calls`,
`uploadKeysExtra Q_tot calls ≤ (work + submissions + calls) / 2^143`. -/
theorem redirect_uploadKeys_extra_le (work submissions calls : Nat) (hc : calls ≤ 2 ^ 20) :
    uploadKeysExtra ((work : ℚ) + 1111 * (submissions : ℚ) + 28423216 * (calls : ℚ)) calls ≤
      ((work + submissions + calls : Nat) : ℚ) / (2 : ℚ) ^ 143 := by
  unfold uploadKeysExtra
  have hcq : (calls : ℚ) ≤ 2 ^ 20 := by exact_mod_cast hc
  have hQ : (work : ℚ) + 1111 * (submissions : ℚ) + 28423216 * (calls : ℚ) ≤
      28423216 * ((work + submissions + calls : Nat) : ℚ) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℚ) work, Nat.cast_nonneg (α := ℚ) submissions,
      Nat.cast_nonneg (α := ℚ) calls]
  have hqterm :
      ((work : ℚ) + 1111 * (submissions : ℚ) + 28423216 * (calls : ℚ)) * (8 * (calls : ℚ)) /
        (2 : ℚ) ^ 192 ≤
      28423216 * ((work + submissions + calls : Nat) : ℚ) * (8 * (2 ^ 20 : ℚ)) / (2 : ℚ) ^ 192 := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul hQ (by linarith) (by positivity) (by positivity)
  have hcoll := uploadKeys_collisions_le calls hc
  have hcW : (calls : ℚ) ≤ ((work + submissions + calls : Nat) : ℚ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℚ) work, Nat.cast_nonneg (α := ℚ) submissions]
  have hW0 : (0 : ℚ) ≤ ((work + submissions + calls : Nat) : ℚ) := Nat.cast_nonneg _
  norm_num at hqterm hcoll ⊢
  linarith

#print axioms uploadKeys_per_query_le
#print axioms uploadKeys_collisions_le
#print axioms uploadKeysExtra_phase_le
#print axioms arithmetic_allSlots_with_uploadKeys
#print axioms redirect_uploadKeys_extra_le

end PTOP.R2L.FixKeys
