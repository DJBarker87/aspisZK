import AspisHonestValueTrace

/-! W16 clean-replay helper (Finding F-W16-2):
`AspisHonestValueTrace` in the published `relayer` selection (`landing-20261201`) predates the
fee-branch `putValuesOf` / `value_holds_of` / `cell_base10` additions. Because the published
`.olean` of `AspisHonestValueTrace` is used unmodified, those additions live in this non-published
extension module under the same namespace `AspisRefine.HonestValueTrace`. -/
set_option autoImplicit false
namespace AspisRefine.HonestValueTrace
open R0P
variable {K : Type} [Field K]
/-! ## Any fee: the value region for an arbitrary honest witness

`putValues` above is the fixed spend 2 = 1 + 1 with fee 0, so its `value_holds` needs
`pub.fee_amount.val = 0` (for a nonzero fee its second conservation lane reads 1 - 1 - fee).
`putValuesOf x y z` is the same region for any honest witness (input `x`, first output `y`,
change `z`), written cell by cell as the Rust prover writes it:

* `pair_trace.rs` `write_value_aux` (legacy rows 960.., copied to 1008.. by the forest
  trace): value `k` at base row `1008 + 2k` has bit `i` at `(base, i)` for `i < 10`,
  `(base + 1, i - 10)` for `10 <= i < 20`, `(base ^ 12, i - 20)` for `20 <= i < 30`,
  each `M31((raw >> i) & 1)`, and the raw value at `(base, 10)`; then
  `(1014, 0) = v0`, `(1014, 1) = v1`, `(1014, 2) = partial`, `(1015, 0) = partial`,
  `(1015, 1) = v2`, where `partial = M31(v0).sub(M31(v1))`.
* `fee_conservation.rs` `write_partial_bits` / `partial_bit_cell`: bit `b` of the canonical
  partial at `(1014, 3 + b)` for `b < 10`, `(1015, 2 + b - 10)` for `10 <= b < 24`,
  `(1018, 10 + b - 24)` for `24 <= b < 30`.
* The two range padding cells `(base + 1, 10)` and `(base ^ 12, 10)` are not written by the
  prover and stay zero, as in `putValues`.

Every other cell is left as `A`.  With `y <= x < 2^30` the canonical representative of the
M31 difference is the natural number `x - y`; its bits are what `write_partial_bits` reads. -/

/-- `(n >> i) & 1` as a natural number (`bitN_eq_shift` below). -/
def bitN (n i : Nat) : Nat := n / 2 ^ i % 2

/-- The cell value `M31((n >> i) & 1)`, lifted to `K`. -/
def bitK (n i : Nat) : K := (bitN n i : K)

theorem bitN_eq_shift (n i : Nat) : bitN n i = (n >>> i) &&& 1 := by
  rw [bitN, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

/-- The value written at base row `1008 + 2k`: input, first output, change. -/
def valAt (x y z k : Nat) : Nat := if k = 0 then x else if k = 1 then y else z

/-- Value index of the xor-12 partner rows 1020 = 1008^12, 1022 = 1010^12, 1016 = 1012^12. -/
def xorIndex (b : Nat) : Nat := if b = 1020 then 0 else if b = 1022 then 1 else 2

/-- The honest value region for input `x`, first output `y`, change `z`. -/
def putValuesOf (x y z : Nat) (A : Trace K) : Trace K := fun c b =>
  if b.val = 1014 ∧ c.val ≤ 12 then
    if c.val = 0 then (x : K) else if c.val = 1 then (y : K)
    else if c.val = 2 then (x : K) - (y : K) else bitK (x - y) (c.val - 3)
  else if b.val = 1015 ∧ c.val ≤ 15 then
    if c.val = 0 then (x : K) - (y : K) else if c.val = 1 then (z : K)
    else bitK (x - y) (c.val + 8)
  else if b.val = 1018 ∧ 10 ≤ c.val ∧ c.val ≤ 15 then bitK (x - y) (c.val + 14)
  else if c.val < 11 then
    if b.val = 1008 ∨ b.val = 1010 ∨ b.val = 1012 then
      if c.val = 10 then (valAt x y z ((b.val - 1008) / 2) : K)
      else bitK (valAt x y z ((b.val - 1008) / 2)) c.val
    else if b.val = 1009 ∨ b.val = 1011 ∨ b.val = 1013 then
      if c.val = 10 then 0 else bitK (valAt x y z ((b.val - 1009) / 2)) (10 + c.val)
    else if b.val = 1020 ∨ b.val = 1022 ∨ b.val = 1016 then
      if c.val = 10 then 0 else bitK (valAt x y z (xorIndex b.val)) (20 + c.val)
    else A c b
  else A c b

theorem bitK_bool (n i : Nat) : bitK (K := K) n i = 0 ∨ bitK (K := K) n i = 1 := by
  unfold bitK bitN
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;> simp [h]

theorem bitK_sq (n i : Nat) : bitK (K := K) n i ^ 2 - bitK n i = 0 := by
  rcases bitK_bool (K := K) n i with h | h <;> rw [h] <;> ring

theorem sum_bitN (n k : Nat) : ∑ i ∈ Finset.range k, bitN n i * 2 ^ i = n % 2 ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
      rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, bitN]
      ring

theorem sum_bitK (n k : Nat) (hn : n < 2 ^ k) :
    ∑ i ∈ Finset.range k, bitK (K := K) n i * 2 ^ i = (n : K) := by
  have h := sum_bitN n k
  rw [Nat.mod_eq_of_lt hn] at h
  have hc : ((∑ i ∈ Finset.range k, bitN n i * 2 ^ i : Nat) : K) = (n : K) := by rw [h]
  rw [← hc]
  simp only [bitK, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Thirty bits reconstruct a 30-bit number, in the expanded shape of `value_range_zero_iff`. -/
theorem reconstruct30 (n : Nat) (hn : n < 2 ^ 30) :
    (n : K) = ((bitK n 0 + 2 * bitK n 1 + 4 * bitK n 2 + 8 * bitK n 3 + 16 * bitK n 4 +
        32 * bitK n 5 + 64 * bitK n 6 + 128 * bitK n 7 + 256 * bitK n 8 + 512 * bitK n 9) +
      (bitK n 10 + 2 * bitK n 11 + 4 * bitK n 12 + 8 * bitK n 13 + 16 * bitK n 14 +
        32 * bitK n 15 + 64 * bitK n 16 + 128 * bitK n 17 + 256 * bitK n 18 + 512 * bitK n 19) *
          1024) +
      (bitK n 20 + 2 * bitK n 21 + 4 * bitK n 22 + 8 * bitK n 23 + 16 * bitK n 24 +
        32 * bitK n 25 + 64 * bitK n 26 + 128 * bitK n 27 + 256 * bitK n 28 + 512 * bitK n 29) *
          1048576 := by
  rw [← sum_bitK (K := K) n 30 hn]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- One value row satisfies its 33 range lanes when its cells hold the bits of a 30-bit value. -/
theorem range_of_bits (o : Openings K) (n : Nat) (hn : n < 2 ^ 30)
    (hz : ∀ i : Fin 16, i.val < 10 → o.z i = bitK n i.val) (hz10 : o.z 10 = (n : K))
    (hs : ∀ i : Fin 16, i.val < 10 → o.succ i = bitK n (10 + i.val)) (hs10 : o.succ 10 = 0)
    (hx : ∀ i : Fin 16, i.val < 10 → o.xor12 i = bitK n (20 + i.val)) (hx10 : o.xor12 10 = 0) :
    ∀ r ∈ valueRange o, r = 0 := by
  rw [value_range_zero_iff]
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, ?_, hs10, hx10⟩
  · rw [hz _ (by simp)]; exact bitK_bool n _
  · rw [hs _ (by simp)]; exact bitK_bool n _
  · rw [hx _ (by simp)]; exact bitK_bool n _
  · have z0 : o.z 0 = bitK n 0 := hz 0 (by decide)
    have z1 : o.z 1 = bitK n 1 := hz 1 (by decide)
    have z2 : o.z 2 = bitK n 2 := hz 2 (by decide)
    have z3 : o.z 3 = bitK n 3 := hz 3 (by decide)
    have z4 : o.z 4 = bitK n 4 := hz 4 (by decide)
    have z5 : o.z 5 = bitK n 5 := hz 5 (by decide)
    have z6 : o.z 6 = bitK n 6 := hz 6 (by decide)
    have z7 : o.z 7 = bitK n 7 := hz 7 (by decide)
    have z8 : o.z 8 = bitK n 8 := hz 8 (by decide)
    have z9 : o.z 9 = bitK n 9 := hz 9 (by decide)
    have s0 : o.succ 0 = bitK n 10 := hs 0 (by decide)
    have s1 : o.succ 1 = bitK n 11 := hs 1 (by decide)
    have s2 : o.succ 2 = bitK n 12 := hs 2 (by decide)
    have s3 : o.succ 3 = bitK n 13 := hs 3 (by decide)
    have s4 : o.succ 4 = bitK n 14 := hs 4 (by decide)
    have s5 : o.succ 5 = bitK n 15 := hs 5 (by decide)
    have s6 : o.succ 6 = bitK n 16 := hs 6 (by decide)
    have s7 : o.succ 7 = bitK n 17 := hs 7 (by decide)
    have s8 : o.succ 8 = bitK n 18 := hs 8 (by decide)
    have s9 : o.succ 9 = bitK n 19 := hs 9 (by decide)
    have x0 : o.xor12 0 = bitK n 20 := hx 0 (by decide)
    have x1 : o.xor12 1 = bitK n 21 := hx 1 (by decide)
    have x2 : o.xor12 2 = bitK n 22 := hx 2 (by decide)
    have x3 : o.xor12 3 = bitK n 23 := hx 3 (by decide)
    have x4 : o.xor12 4 = bitK n 24 := hx 4 (by decide)
    have x5 : o.xor12 5 = bitK n 25 := hx 5 (by decide)
    have x6 : o.xor12 6 = bitK n 26 := hx 6 (by decide)
    have x7 : o.xor12 7 = bitK n 27 := hx 7 (by decide)
    have x8 : o.xor12 8 = bitK n 28 := hx 8 (by decide)
    have x9 : o.xor12 9 = bitK n 29 := hx 9 (by decide)
    rw [hz10, z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9,
      x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]
    exact reconstruct30 n hn

section cells
variable (x y z : Nat) (A : Trace K)

theorem cell_base (c : Fin 29) (b : Fin 1024) (hb : b.val = 1008 ∨ b.val = 1010 ∨ b.val = 1012)
    (hc : c.val < 10) :
    putValuesOf x y z A c b = bitK (valAt x y z ((b.val - 1008) / 2)) c.val := by
  unfold putValuesOf
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    if_pos hb, if_neg (by omega)]

theorem cell_base10 (c : Fin 29) (b : Fin 1024) (hb : b.val = 1008 ∨ b.val = 1010 ∨ b.val = 1012)
    (hc : c.val = 10) :
    putValuesOf x y z A c b = (valAt x y z ((b.val - 1008) / 2) : K) := by
  unfold putValuesOf
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    if_pos hb, if_pos hc]

theorem cell_succ (c : Fin 29) (b : Fin 1024) (hb : b.val = 1009 ∨ b.val = 1011 ∨ b.val = 1013)
    (hc : c.val < 10) :
    putValuesOf x y z A c b = bitK (valAt x y z ((b.val - 1009) / 2)) (10 + c.val) := by
  unfold putValuesOf
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    if_neg (by omega), if_pos hb, if_neg (by omega)]

theorem cell_succ10 (c : Fin 29) (b : Fin 1024) (hb : b.val = 1009 ∨ b.val = 1011 ∨ b.val = 1013)
    (hc : c.val = 10) : putValuesOf x y z A c b = 0 := by
  unfold putValuesOf
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    if_neg (by omega), if_pos hb, if_pos hc]

theorem cell_xor (c : Fin 29) (b : Fin 1024) (hb : b.val = 1020 ∨ b.val = 1022 ∨ b.val = 1016)
    (hc : c.val < 10) :
    putValuesOf x y z A c b = bitK (valAt x y z (xorIndex b.val)) (20 + c.val) := by
  unfold putValuesOf
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    if_neg (by omega), if_neg (by omega), if_pos hb, if_neg (by omega)]

theorem cell_xor10 (c : Fin 29) (b : Fin 1024) (hb : b.val = 1020 ∨ b.val = 1022 ∨ b.val = 1016)
    (hc : c.val = 10) : putValuesOf x y z A c b = 0 := by
  unfold putValuesOf
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    if_neg (by omega), if_neg (by omega), if_pos hb, if_pos hc]

theorem cell_partial_lo (c : Fin 29) (b : Fin 1024) (hb : b.val = 1014)
    (hc : 3 ≤ c.val) (hc' : c.val ≤ 12) :
    putValuesOf x y z A c b = bitK (x - y) (c.val - 3) := by
  unfold putValuesOf
  rw [if_pos ⟨hb, hc'⟩, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem cell_partial_mid (c : Fin 29) (b : Fin 1024) (hb : b.val = 1015)
    (hc : 2 ≤ c.val) (hc' : c.val ≤ 15) :
    putValuesOf x y z A c b = bitK (x - y) (c.val + 8) := by
  unfold putValuesOf
  rw [if_neg (by omega), if_pos ⟨hb, hc'⟩, if_neg (by omega), if_neg (by omega)]

theorem cell_partial_hi (c : Fin 29) (b : Fin 1024) (hb : b.val = 1018)
    (hc : 10 ≤ c.val) (hc' : c.val ≤ 15) :
    putValuesOf x y z A c b = bitK (x - y) (c.val + 14) := by
  unfold putValuesOf
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨hb, hc, hc'⟩]

theorem cell_1014 :
    putValuesOf x y z A 0 1014 = (x : K) ∧ putValuesOf x y z A 1 1014 = (y : K) ∧
      putValuesOf x y z A 2 1014 = (x : K) - (y : K) := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold putValuesOf <;>
    rw [if_pos ⟨rfl, by decide⟩] <;> rfl

theorem cell_1015 :
    putValuesOf x y z A 0 1015 = (x : K) - (y : K) ∧ putValuesOf x y z A 1 1015 = (z : K) := by
  refine ⟨?_, ?_⟩ <;> unfold putValuesOf <;>
    rw [if_neg (by decide), if_pos ⟨rfl, by decide⟩] <;> rfl

/-- Outside rows 1008..1023 nothing is changed. -/
theorem putValuesOf_early (c : Fin 29) (b : Fin 1024) (hb : b.val < 1008) :
    putValuesOf x y z A c b = A c b := by
  unfold putValuesOf
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  split_ifs <;> first | rfl | omega

end cells

/-- The honest-witness bounds: input `x < 2^30` and `x = y + z + fee`. -/
theorem valAt_lt (x y z fee k : Nat) (hx : x < 2 ^ 30) (hcons : x = y + z + fee) :
    valAt x y z k < 2 ^ 30 := by
  unfold valAt; split_ifs <;> omega

/-- The 30 partial bits of `putValuesOf` are the bits of `x - y`. -/
theorem partial_bits_of (x y z : Nat) (A : Trace K) (b : Nat) (hb : b < 30) :
    feeBit (rowOpenings (putValuesOf x y z A) 1014) b = bitK (x - y) b := by
  unfold feeBit
  by_cases h1 : b < 10
  · rw [if_pos h1, dif_pos (by omega)]
    simp only [rowOpenings]
    rw [cell_partial_lo x y z A (Fin.castLE (by norm_num) (⟨3 + b, by omega⟩ : Fin 16)) 1014 rfl
      (by simp) (by simp; omega)]
    congr 1; simp
  · rw [if_neg h1]
    by_cases h2 : b < 24
    · rw [if_pos h2, dif_pos (by omega)]
      simp only [rowOpenings]
      rw [cell_partial_mid x y z A (Fin.castLE (by norm_num) (⟨b - 8, by omega⟩ : Fin 16))
        (succRow 1014) rfl (by simp; omega) (by simp; omega)]
      congr 1; simp; omega
    · rw [if_neg h2, dif_pos (by omega)]
      simp only [rowOpenings]
      rw [cell_partial_hi x y z A (Fin.castLE (by norm_num) (⟨b - 14, by omega⟩ : Fin 16))
        (xor12Row 1014) (by decide) (by simp; omega) (by simp; omega)]
      congr 1; simp; omega

/-- Relayer v2, any fee: the honest value region satisfies the whole value family for every
honest witness, i.e. input `x < 2^30` with `x = y + z + fee`.  There is no condition on the
fee beyond the honest conservation itself (which forces `fee <= x < 2^30`). -/
theorem value_holds_of (pub : Public K) (A : Trace K) (x y z : Nat)
    (hx : x < 2 ^ 30) (hcons : x = y + z + pub.fee_amount.val) :
    Holds valueFamily pub (putValuesOf x y z A) := by
  have hyx : y ≤ x := by omega
  have hp : x - y < 2 ^ 30 := by omega
  rw [value_holds_rows_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb
    have hbv : b.val = 1008 ∨ b.val = 1010 ∨ b.val = 1012 := by
      rcases hb with rfl | rfl | rfl <;> decide
    have hsv : (succRow b).val = 1009 ∨ (succRow b).val = 1011 ∨ (succRow b).val = 1013 := by
      rcases hb with rfl | rfl | rfl <;> decide
    have hxv : (xor12Row b).val = 1020 ∨ (xor12Row b).val = 1022 ∨ (xor12Row b).val = 1016 := by
      rcases hb with rfl | rfl | rfl <;> decide
    have hsi : ((succRow b).val - 1009) / 2 = (b.val - 1008) / 2 := by
      rcases hb with rfl | rfl | rfl <;> decide
    have hxi : xorIndex (xor12Row b).val = (b.val - 1008) / 2 := by
      rcases hb with rfl | rfl | rfl <;> decide
    apply range_of_bits _ (valAt x y z ((b.val - 1008) / 2))
      (valAt_lt x y z _ _ hx hcons)
    · intro i hi
      simp only [rowOpenings]
      rw [cell_base x y z A (Fin.castLE (by norm_num) i) b hbv (by simpa using hi)]
      rfl
    · simp only [rowOpenings]
      exact cell_base10 x y z A (Fin.castLE (by norm_num) (10 : Fin 16)) b hbv rfl
    · intro i hi
      simp only [rowOpenings]
      rw [cell_succ x y z A (Fin.castLE (by norm_num) i) _ hsv (by simpa using hi), hsi]
      rfl
    · simp only [rowOpenings]
      exact cell_succ10 x y z A (Fin.castLE (by norm_num) (10 : Fin 16)) _ hsv rfl
    · intro i hi
      simp only [rowOpenings]
      rw [cell_xor x y z A (Fin.castLE (by norm_num) i) _ hxv (by simpa using hi), hxi]
      rfl
    · simp only [rowOpenings]
      exact cell_xor10 x y z A (Fin.castLE (by norm_num) (10 : Fin 16)) _ hxv rfl
  · unfold feePartialRange
    rw [List.forall_mem_ofFn_iff]
    intro j
    by_cases hj : j.val < 30
    · simp only [hj, if_true]
      rw [partial_bits_of x y z A j.val hj]
      exact bitK_sq _ _
    · simp only [hj, if_false]
      have hs : ∑ b ∈ Finset.range 30, feeBit (rowOpenings (putValuesOf x y z A) 1014) b * 2 ^ b =
          ((x - y : Nat) : K) := by
        rw [← sum_bitK (K := K) (x - y) 30 hp]
        apply Finset.sum_congr rfl
        intro b hb
        rw [partial_bits_of x y z A b (Finset.mem_range.mp hb)]
      rw [hs]
      change putValuesOf x y z A 2 1014 - _ = 0
      rw [(cell_1014 x y z A).2.2, Nat.cast_sub hyx, sub_self]
  · rw [(cell_1014 x y z A).1, (cell_1014 x y z A).2.1, (cell_1014 x y z A).2.2]
    ring
  · rw [(cell_1015 x y z A).1, (cell_1015 x y z A).2, hcons]
    push_cast
    ring

#print axioms bitN_eq_shift
#print axioms reconstruct30
#print axioms range_of_bits
#print axioms partial_bits_of
#print axioms putValuesOf_early
#print axioms value_holds_of
end AspisRefine.HonestValueTrace
