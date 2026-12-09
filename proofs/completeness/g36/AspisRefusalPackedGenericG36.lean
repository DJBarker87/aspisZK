import AspisRefusalPackedCoreG36
import AspisCompleteV2Guard3Chart
import AspisRefusalRaw112G35

/-!
# G36 Generic Packed-Nat Arithmetic, LU Soundness, and Masked `QM31` Step Lemmas

Proves soundness of the depth-bounded pure-`Init` packed-Nat checkers in
`AspisRefusalPackedCoreG36` (using structural-fuel `allRange`, `sumRange`, `repSlot`,
`packRange`, and `BTree` so every `by decide` stays well under default `maxRecDepth = 512`).
-/

set_option autoImplicit false

namespace AspisG36.PackedGeneric

open scoped BigOperators
open FieldInstance54
open PTOP.GuardModel
open AspisG35.QRingGeneric
open AspisG35.Raw112
open AspisG36.PackedCore

/-- Pack `f : Fin n → ℕ` into a single `Nat` at 80 bits per slot. -/
def packFin {n : ℕ} (f : Fin n → ℕ) : ℕ :=
  ∑ j : Fin n, f j * 2 ^ (80 * j.val)

/-! ## 1. Bit-level `slot` and `packFin` lemmas -/

theorem slot_eq_div_mod (x j : ℕ) : slot x j = (x / 2 ^ (80 * j)) % 2 ^ 80 := by
  unfold slot SLOT_MASK
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]

theorem slot_lt (x j : ℕ) : slot x j < 2 ^ 80 := by
  rw [slot_eq_div_mod]
  exact Nat.mod_lt _ (by positivity)

theorem testBit_slot (x j b : ℕ) :
    (slot x j).testBit b = (decide (b < 80) && x.testBit (80 * j + b)) := by
  rw [slot_eq_div_mod, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]

theorem packFin_lt {n : ℕ} (f : Fin n → ℕ) (hf : ∀ j, f j < 2 ^ 80) :
    packFin f < 2 ^ (80 * n) := by
  induction n with
  | zero => simp [packFin]
  | succ n ih =>
    unfold packFin
    rw [Fin.sum_univ_castSucc]
    have hlt : packFin (fun j : Fin n => f j.castSucc) < 2 ^ (80 * n) :=
      ih (fun j => f j.castSucc) (fun j => hf j.castSucc)
    have hlast : f (Fin.last n) ≤ 2 ^ 80 - 1 := Nat.le_sub_one_of_lt (hf (Fin.last n))
    have h1 : packFin (fun j : Fin n => f j.castSucc) + f (Fin.last n) * 2 ^ (80 * n)
        < 2 ^ (80 * n) + (2 ^ 80 - 1) * 2 ^ (80 * n) := by
      have hm := Nat.mul_le_mul_right (2 ^ (80 * n)) hlast
      omega
    have h2 : 2 ^ (80 * n) + (2 ^ 80 - 1) * 2 ^ (80 * n) = 2 ^ (80 * (n + 1)) := by
      have : 2 ^ (80 * (n + 1)) = 2 ^ 80 * 2 ^ (80 * n) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      rw [this, Nat.sub_mul, one_mul]
      have hge : 2 ^ (80 * n) ≤ 2 ^ 80 * 2 ^ (80 * n) :=
        Nat.le_mul_of_pos_left _ (by positivity)
      omega
    simpa [packFin] using h1.trans_eq h2

theorem testBit_packFin {n : ℕ} (f : Fin n → ℕ) (hf : ∀ j, f j < 2 ^ 80) (k : ℕ) :
    (packFin f).testBit k =
      if h : k / 80 < n then (f ⟨k / 80, h⟩).testBit (k % 80) else false := by
  induction n generalizing k with
  | zero => simp [packFin]
  | succ n ih =>
    have hsplit : packFin f =
        packFin (fun j : Fin n => f j.castSucc) + f (Fin.last n) * 2 ^ (80 * n) := by
      unfold packFin; rw [Fin.sum_univ_castSucc]; rfl
    have hlt := packFin_lt (fun j : Fin n => f j.castSucc) (fun j => hf j.castSucc)
    rw [hsplit, Nat.add_comm, Nat.mul_comm (f (Fin.last n)), Nat.testBit_two_pow_mul_add _ hlt]
    by_cases hkn : k < 80 * n
    · have hdiv : k / 80 < n := Nat.div_lt_of_lt_mul hkn
      have hdiv_succ : k / 80 < n + 1 := by omega
      rw [if_pos hkn, dif_pos hdiv_succ, ih (fun j => f j.castSucc) (fun j => hf j.castSucc) k,
          dif_pos hdiv]
      rfl
    · rw [if_neg hkn]
      by_cases hkn2 : k < 80 * (n + 1)
      · have hdiv_eq : k / 80 = n := by omega
        have hdiv_succ : k / 80 < n + 1 := by omega
        have hsub : k - 80 * n = k % 80 := by omega
        rw [dif_pos hdiv_succ, hsub]
        have hfin : (⟨k / 80, hdiv_succ⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hdiv_eq
        rw [hfin]
      · have hdiv_ge : ¬ (k / 80 < n + 1) := by omega
        rw [dif_neg hdiv_ge]
        apply Nat.testBit_lt_two_pow
        have h80 : 80 ≤ k - 80 * n := by omega
        exact (hf (Fin.last n)).trans_le (Nat.pow_le_pow_right (by omega) h80)

theorem slot_packFin {n : ℕ} (f : Fin n → ℕ) (hf : ∀ j, f j < 2 ^ 80) (j : Fin n) :
    slot (packFin f) j.val = f j := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_slot]
  by_cases hb : b < 80
  · rw [decide_eq_true hb, Bool.true_and, testBit_packFin f hf]
    have hdiv : (80 * j.val + b) / 80 = j.val := by omega
    have hmod : (80 * j.val + b) % 80 = b := by omega
    have hlt : (80 * j.val + b) / 80 < n := by omega
    rw [dif_pos hlt, hmod]
    have hfin : (⟨(80 * j.val + b) / 80, hlt⟩ : Fin n) = j := Fin.ext hdiv
    rw [hfin]
  · rw [decide_eq_false hb, Bool.false_and]
    symm
    exact Nat.testBit_lt_two_pow ((hf j).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))

theorem packFin_slot {n : ℕ} (x : ℕ) (hx : x >>> (80 * n) = 0) :
    packFin (fun j : Fin n => slot x j.val) = x := by
  have hxlt : x < 2 ^ (80 * n) := by
    rw [Nat.shiftRight_eq_div_pow] at hx
    exact (Nat.div_eq_zero_iff_lt (by positivity)).mp hx
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_packFin _ (fun j => slot_lt x j.val)]
  by_cases hk : k / 80 < n
  · rw [dif_pos hk, testBit_slot]
    have hmod : k % 80 < 80 := Nat.mod_lt k (by omega)
    rw [decide_eq_true hmod, Bool.true_and]
    change x.testBit (80 * (k / 80) + k % 80) = x.testBit k
    rw [Nat.div_add_mod]
  · rw [dif_neg hk]
    symm
    exact Nat.testBit_lt_two_pow (hxlt.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))

theorem packFin_injective {n : ℕ} {f g : Fin n → ℕ}
    (hf : ∀ j, f j < 2 ^ 80) (hg : ∀ j, g j < 2 ^ 80)
    (heq : packFin f = packFin g) : ∀ j : Fin n, f j = g j := by
  intro j
  rw [← slot_packFin f hf j, ← slot_packFin g hg j, heq]

/-! ## 2. Bitmask slot bounds and slot-wise masking -/

def hiMask (n s : ℕ) : ℕ :=
  packFin (fun _ : Fin n => (2 ^ (80 - s) - 1) * 2 ^ s)

theorem slot_lt_of_hiMask {n s : ℕ} (hs : s ≤ 80) (x : ℕ)
    (hmask : x &&& hiMask n s = 0) (j : Fin n) :
    slot x j.val < 2 ^ s := by
  have hslot_hi : ∀ b, s ≤ b → b < 80 → (slot x j.val).testBit b = false := by
    intro b hsb hb80
    have h1 : (x &&& hiMask n s).testBit (80 * j.val + b) = false := by
      rw [hmask]; simp
    rw [Nat.testBit_and] at h1
    have hhi_lt : (2 ^ (80 - s) - 1) * 2 ^ s < 2 ^ 80 := by
      have : (2 ^ (80 - s) - 1) * 2 ^ s = 2 ^ 80 - 2 ^ s := by
        rw [Nat.sub_mul, one_mul, ← Nat.pow_add, Nat.sub_add_cancel hs]
      rw [this]
      exact Nat.sub_lt (by positivity) (by positivity)
    have h2 : (hiMask n s).testBit (80 * j.val + b) = true := by
      unfold hiMask
      rw [testBit_packFin _ (fun _ => hhi_lt)]
      have hdiv : (80 * j.val + b) / 80 = j.val := by omega
      have hmod : (80 * j.val + b) % 80 = b := by omega
      have hlt : (80 * j.val + b) / 80 < n := by omega
      rw [dif_pos hlt, hmod, Nat.mul_comm, Nat.testBit_two_pow_mul]
      rw [decide_eq_true hsb, Bool.true_and, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (by omega)
    rw [h2, Bool.and_true] at h1
    rw [testBit_slot, decide_eq_true hb80, Bool.true_and, h1]
  have hlt80 := slot_lt x j.val
  have hzero : ∀ b, s ≤ b → (slot x j.val).testBit b = false := by
    intro b hsb
    by_cases hb80 : b < 80
    · exact hslot_hi b hsb hb80
    · exact Nat.testBit_lt_two_pow (hlt80.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
  have hmod : slot x j.val = slot x j.val % 2 ^ s := by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_mod_two_pow]
    by_cases hbs : b < s
    · rw [decide_eq_true hbs, Bool.true_and]
    · rw [decide_eq_false hbs, Bool.false_and, hzero b (by omega)]
  rw [hmod]
  exact Nat.mod_lt _ (by positivity)

def selectMask {n : ℕ} (p : Fin n → Bool) : ℕ :=
  packFin (fun j : Fin n => if p j then SLOT_MASK else 0)

theorem slot_land_selectMask {n : ℕ} (p : Fin n → Bool) (x : ℕ) (j : Fin n) :
    slot (x &&& selectMask p) j.val = if p j then slot x j.val else 0 := by
  have hsm_lt : ∀ i : Fin n, (if p i then SLOT_MASK else 0) < 2 ^ 80 := by
    intro i; split_ifs <;> simp [SLOT_MASK]
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_slot, Nat.testBit_and]
  by_cases hb : b < 80
  · rw [decide_eq_true hb, Bool.true_and]
    unfold selectMask
    rw [testBit_packFin _ hsm_lt]
    have hdiv : (80 * j.val + b) / 80 = j.val := by omega
    have hmod : (80 * j.val + b) % 80 = b := by omega
    have hlt : (80 * j.val + b) / 80 < n := by omega
    rw [dif_pos hlt, hmod]
    have hfin : (⟨(80 * j.val + b) / 80, hlt⟩ : Fin n) = j := Fin.ext hdiv
    rw [hfin]
    cases hp : p j
    · simp
    · simp only [↓reduceIte, testBit_slot, decide_eq_true hb, Bool.true_and]
      have hmask_bit : SLOT_MASK.testBit b = true := by
        unfold SLOT_MASK
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hb
      rw [hmask_bit, Bool.and_true]
  · rw [decide_eq_false hb, Bool.false_and]
    split_ifs
    · rw [testBit_slot, decide_eq_false hb, Bool.false_and]
    · simp

theorem slot_shiftLeft_lt (x k j : ℕ) (hjk : j < k) :
    slot (x <<< (80 * k)) j = 0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_slot, Nat.zero_testBit]
  by_cases hb : b < 80
  · rw [decide_eq_true hb, Bool.true_and, Nat.testBit_shiftLeft]
    have hlt : 80 * j + b < 80 * k := by omega
    rw [decide_eq_false (by omega), Bool.false_and]
  · rw [decide_eq_false hb, Bool.false_and]

theorem slot_shiftLeft_self (x k : ℕ) :
    slot (x <<< (80 * k)) k = x &&& SLOT_MASK := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_slot, Nat.testBit_and]
  by_cases hb : b < 80
  · rw [decide_eq_true hb, Bool.true_and, Nat.testBit_shiftLeft]
    have hge : 80 * k ≤ 80 * k + b := by omega
    have hsub : 80 * k + b - 80 * k = b := by omega
    have hmask : SLOT_MASK.testBit b = true := by
      unfold SLOT_MASK
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hb
    rw [decide_eq_true hge, Bool.true_and, hsub, hmask, Bool.and_true]
  · rw [decide_eq_false hb, Bool.false_and]
    have hmask : SLOT_MASK.testBit b = false := by
      unfold SLOT_MASK
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      exact decide_eq_false hb
    rw [hmask, Bool.and_false]

/-! ## 3. Structural-fuel `allRange`, `sumRange`, `repSlot`, `packRange` soundness -/

theorem allRangeAux_spec :
    ∀ (fuel : ℕ) (p : ℕ → Bool) (lo len : ℕ),
      allRangeAux fuel p lo len = true → ∀ k, lo ≤ k → k < lo + len → p k = true
  | 0, _, _, _, h => by simp [allRangeAux] at h
  | _ + 1, _, _, 0, _ => by intro k h1 h2; omega
  | _ + 1, p, lo, 1, h => by
      intro k h1 h2
      have hk : k = lo := by omega
      subst hk; simpa [allRangeAux] using h
  | fuel + 1, p, lo, n + 2, h => by
      simp only [allRangeAux, Bool.and_eq_true] at h
      intro k h1 h2
      set half := (n + 2) / 2
      by_cases hk : k < lo + half
      · exact allRangeAux_spec fuel p lo half h.1 k h1 hk
      · exact allRangeAux_spec fuel p (lo + half) (n + 2 - half) h.2 k (by omega) (by omega)

theorem allRange_spec {p : ℕ → Bool} {lo len : ℕ} (h : allRange p lo len = true) :
    ∀ k, lo ≤ k → k < lo + len → p k = true :=
  allRangeAux_spec 16 p lo len h

theorem sumRange_eq_fin (f : ℕ → ℕ) (lo len : ℕ) (hlen : len ≤ 2 ^ 15) :
    sumRange f lo len = ∑ j : Fin len, f (lo + j.val) := by
  unfold sumRange
  have haux : ∀ (fuel : ℕ) (lo len : ℕ),
      len ≤ 2 ^ (fuel - 1) → 0 < fuel → sumRangeAux fuel f lo len = ∑ j : Fin len, f (lo + j.val) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ h; omega
    | succ fuel ih =>
      intro lo len hlen _
      cases len with
      | zero => simp [sumRangeAux]
      | succ len' =>
        cases len' with
        | zero => simp [sumRangeAux]
        | succ n =>
          cases fuel with
          | zero => simp at hlen
          | succ fuel' =>
            unfold sumRangeAux; dsimp only
            simp only [Nat.add_sub_cancel] at hlen
            set m := n + 2
            set half := m / 2
            have hpow : 2 ^ (fuel' + 1) = 2 ^ fuel' + 2 ^ fuel' := by rw [Nat.pow_succ]; omega
            have hm_le : m ≤ 2 ^ fuel' + 2 ^ fuel' := by simpa [m, hpow] using hlen
            have h1 : half ≤ 2 ^ (fuel' + 1 - 1) := by simp; omega
            have h2 : m - half ≤ 2 ^ (fuel' + 1 - 1) := by simp; omega
            rw [ih lo half h1 (by omega), ih (lo + half) (m - half) h2 (by omega)]
            have hm : m = half + (m - half) := by omega
            have hsplit : ∑ j : Fin m, f (lo + j.val) =
                ∑ j : Fin (half + (m - half)), f (lo + j.val) := by
              refine Finset.sum_bij (fun (j : Fin m) _ => (⟨j.val, by omega⟩ : Fin (half + (m - half))))
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
                (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, rfl⟩)
                (fun _ _ => rfl)
            rw [hsplit, Fin.sum_univ_add]
            congr 1; refine Finset.sum_congr rfl fun j _ => ?_
            simp [Fin.natAdd, Nat.add_assoc]
  exact haux 16 lo len hlen (by omega)

theorem packFin_shift_split {n m : ℕ} (f : Fin (n + m) → ℕ) :
    packFin f =
      packFin (fun j : Fin n => f ⟨j.val, by omega⟩) +
      (packFin (fun j : Fin m => f ⟨n + j.val, by omega⟩) <<< (80 * n)) := by
  unfold packFin
  rw [Nat.shiftLeft_eq, Fin.sum_univ_add, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : 80 * (n + j.val) = 80 * j.val + 80 * n := by omega
  simp only [Fin.natAdd, Nat.pow_add, h1]
  ring

theorem packFin_congr_len {n m : ℕ} (h : n = m) (f : Fin n → ℕ) (g : Fin m → ℕ)
    (hfg : ∀ (i : ℕ) (hi : i < n), f ⟨i, hi⟩ = g ⟨i, h ▸ hi⟩) :
    packFin f = packFin g := by
  subst h
  unfold packFin
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hfg j.val j.isLt]

theorem repSlotAux_eq_packFin (val : ℕ) :
    ∀ (fuel n : ℕ), n < 2 ^ fuel → repSlotAux fuel val n = packFin (fun _ : Fin n => val)
  | 0, n, hn => by
      have : n = 0 := by simp at hn; omega
      subst this; simp [repSlotAux, packFin]
  | fuel + 1, 0, _ => by simp [repSlotAux, packFin]
  | fuel + 1, n + 1, hn => by
      unfold repSlotAux; dsimp only
      set m := n + 1
      set half := m / 2
      have hpow : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by rw [Nat.pow_succ]; omega
      have hhalf_lt : half < 2 ^ fuel := by omega
      rw [repSlotAux_eq_packFin val fuel half hhalf_lt]
      by_cases heven : m % 2 = 0
      · rw [if_pos (by simp [heven])]
        have hm : m = half + half := by omega
        rw [packFin_congr_len hm _ (fun _ => val) (fun _ _ => rfl),
            packFin_shift_split (n := half) (m := half) (fun _ => val)]
      · rw [if_neg (by simp [heven])]
        have hm : m = 1 + (half + half) := by omega
        rw [packFin_congr_len hm _ (fun _ => val) (fun _ _ => rfl),
            packFin_shift_split (n := 1) (m := half + half) (fun _ => val),
            packFin_shift_split (n := half) (m := half) (fun _ => val)]
        simp [packFin]

theorem hiMaskFast_eq {n : ℕ} (hn : n < 2 ^ 16) (s : ℕ) : hiMaskFast n s = hiMask n s :=
  repSlotAux_eq_packFin _ 16 n hn

theorem packRangeAux_eq_packFin (f : ℕ → ℕ) :
    ∀ (fuel lo len : ℕ), len ≤ 2 ^ (fuel - 1) → 0 < fuel →
      packRangeAux fuel f lo len = packFin (fun j : Fin len => f (lo + j.val)) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; omega
  | succ fuel ih =>
    intro lo len hlen _
    cases len with
    | zero => simp [packRangeAux, packFin]
    | succ len' =>
      cases len' with
      | zero => simp [packRangeAux, packFin]
      | succ n =>
        cases fuel with
        | zero => simp at hlen
        | succ fuel' =>
          unfold packRangeAux; dsimp only
          simp only [Nat.add_sub_cancel] at hlen
          set m := n + 2
          set half := m / 2
          have hpow : 2 ^ (fuel' + 1) = 2 ^ fuel' + 2 ^ fuel' := by rw [Nat.pow_succ]; omega
          have hm_le : m ≤ 2 ^ fuel' + 2 ^ fuel' := by simpa [m, hpow] using hlen
          have h1 : half ≤ 2 ^ (fuel' + 1 - 1) := by simp; omega
          have h2 : m - half ≤ 2 ^ (fuel' + 1 - 1) := by simp; omega
          rw [ih lo half h1 (by omega), ih (lo + half) (m - half) h2 (by omega)]
          have hm : m = half + (m - half) := by omega
          rw [packFin_congr_len hm _ (fun j : Fin (half + (m - half)) => f (lo + j.val)) (fun _ _ => rfl),
              packFin_shift_split (n := half) (m := m - half) (fun j => f (lo + j.val))]
          congr 2; congr 1; funext j; congr 1; rw [Nat.add_assoc]

theorem packRange_eq_packFin (f : ℕ → ℕ) (lo len : ℕ) (hlen : len ≤ 2 ^ 15) :
    packRange f lo len = packFin (fun j : Fin len => f (lo + j.val)) :=
  packRangeAux_eq_packFin f 16 lo len hlen (by omega)

theorem selectMaskFast_eq {n : ℕ} (hn : n ≤ 2 ^ 15) (p : ℕ → Bool) :
    selectMaskFast n p = selectMask (fun j : Fin n => p j.val) := by
  unfold selectMaskFast selectMask
  rw [packRange_eq_packFin _ 0 n hn]
  simp

theorem slot_packRange_zero {n : ℕ} (hn : n ≤ 2 ^ 15) (f : ℕ → ℕ)
    (hf : ∀ j : Fin n, f j.val < 2 ^ 80) (j : Fin n) :
    slot (packRange f 0 n) j.val = f j.val := by
  rw [packRange_eq_packFin _ 0 n hn]
  simpa using slot_packFin (fun k : Fin n => f (0 + k.val)) (fun k => by simpa using hf k) j

/-! ## 4. Linearity of `packFin` and `maskedDot` -/

theorem packFin_add {n : ℕ} (f g : Fin n → ℕ) :
    packFin f + packFin g = packFin (fun j => f j + g j) := by
  unfold packFin
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem packFin_mul_left {n : ℕ} (c : ℕ) (f : Fin n → ℕ) :
    c * packFin f = packFin (fun j => c * f j) := by
  unfold packFin
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem packFin_sum {ι : Type*} {n : ℕ} (s : Finset ι) (f : ι → Fin n → ℕ) :
    ∑ k ∈ s, packFin (f k) = packFin (fun j => ∑ k ∈ s, f k j) := by
  unfold packFin
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]

theorem maskedDot_add_acc : ∀ (ts : List (ℕ × ℕ × ℕ)) (acc : ℕ),
    maskedDot ts acc = acc + maskedDot ts 0
  | [], acc => by simp [maskedDot]
  | (c, x, m) :: rest, acc => by
      simp only [maskedDot, Nat.zero_add]
      rw [maskedDot_add_acc rest (acc + c * (x &&& m)),
          maskedDot_add_acc rest (c * (x &&& m)), Nat.add_assoc]

theorem maskedDot_eq_sum_fin : ∀ (ts : List (ℕ × ℕ × ℕ)),
    maskedDot ts 0 =
      ∑ r : Fin ts.length,
        (ts.get r).1 * ((ts.get r).2.1 &&& (ts.get r).2.2)
  | [] => by simp [maskedDot]
  | (c, x, m) :: rest => by
      simp only [maskedDot, Nat.zero_add, List.length_cons]
      rw [Fin.sum_univ_succ, maskedDot_add_acc, maskedDot_eq_sum_fin rest]
      rfl

/-! ## 5. Packed LU soundness over `M31` (`scheduledChart` and `det ≠ 0`) -/

theorem leading_det_ne_zero_of_LU {K : Type*} [Field K] {n : ℕ}
    (A L U : Matrix (Fin n) (Fin n) K)
    (hLU : A = L * U)
    (hL_zero : ∀ i j : Fin n, i.val < j.val → L i j = 0)
    (hL_diag : ∀ i : Fin n, L i i = 1)
    (hU_zero : ∀ i j : Fin n, j.val < i.val → U i j = 0)
    (hU_diag : ∀ i : Fin n, U i i ≠ 0) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (Matrix.of (fun (i j : Fin m) => A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)).det ≠ 0 := by
  intro m hm
  let Am : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  let Lm : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => L ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  let Um : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => U ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  have hmul : Am = Lm * Um := by
    ext i j
    simp only [Am, Lm, Um, Matrix.of_apply, Matrix.mul_apply]
    rw [hLU, Matrix.mul_apply]
    have hfilt : ∑ k : Fin n, L ⟨i.val, by omega⟩ k * U k ⟨j.val, by omega⟩ =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < m),
          L ⟨i.val, by omega⟩ k * U k ⟨j.val, by omega⟩ := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hnot => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      have hlt : i.val < k.val := Nat.lt_of_lt_of_le i.isLt hnot
      rw [hL_zero ⟨i.val, by omega⟩ k hlt, zero_mul]
    rw [hfilt]
    refine Finset.sum_bij (fun (k : Fin n) (hk : k ∈ Finset.univ.filter (fun k : Fin n => k.val < m)) =>
        (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin m))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩)
      (fun _ _ => rfl)
  change Am.det ≠ 0
  rw [hmul, Matrix.det_mul]
  have hdetL : Lm.det = 1 := by
    have htri : Lm.BlockTriangular OrderDual.toDual := by
      intro i j hij
      exact hL_zero ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
    rw [Matrix.det_of_lowerTriangular Lm htri]
    exact Finset.prod_eq_one fun i _ => hL_diag ⟨i.val, by omega⟩
  have hdetU : Um.det = ∏ i : Fin m, U ⟨i.val, by omega⟩ ⟨i.val, by omega⟩ := by
    have htri : Um.BlockTriangular id := by
      intro i j hij
      exact hU_zero ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
    exact Matrix.det_of_upperTriangular htri
  rw [hdetL, one_mul, hdetU]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hU_diag ⟨i.val, by omega⟩

theorem checkUShifted_spec {n : ℕ} (uShifted : BTree ℕ)
    (hok : checkUShifted n (hiMaskFast n 32) uShifted = true) :
    (∀ k : Fin n, (uShifted.getD 0 k.val <<< (80 * k.val)) >>> (80 * n) = 0) ∧
    (∀ k : Fin n, (uShifted.getD 0 k.val <<< (80 * k.val)) &&& hiMaskFast n 32 = 0) ∧
    (∀ k : Fin n, 0 < slot (uShifted.getD 0 k.val <<< (80 * k.val)) k.val ∧
      slot (uShifted.getD 0 k.val <<< (80 * k.val)) k.val < AspisG36.PackedCore.P) := by
  have hall := allRange_spec hok
  have hk : ∀ k : Fin n,
      (uShifted.getD 0 k.val <<< (80 * k.val)) >>> (80 * n) = 0 ∧
      (uShifted.getD 0 k.val <<< (80 * k.val)) &&& hiMaskFast n 32 = 0 ∧
      0 < (uShifted.getD 0 k.val &&& SLOT_MASK) ∧
      (uShifted.getD 0 k.val &&& SLOT_MASK) < AspisG36.PackedCore.P := by
    intro k
    have h := hall k.val (Nat.zero_le _) (by simpa using k.isLt)
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  refine ⟨fun k => (hk k).1, fun k => (hk k).2.1, fun k => ?_⟩
  rw [slot_shiftLeft_self]
  exact ⟨(hk k).2.2.1, (hk k).2.2.2⟩

theorem checkARows_spec {n len : ℕ} (aRows : BTree ℕ)
    (hok : checkARows n len (hiMaskFast n 32) aRows = true) :
    ∀ (i : ℕ) (_ : i < len),
      aRows.getD 0 i >>> (80 * n) = 0 ∧ aRows.getD 0 i &&& hiMaskFast n 32 = 0 := by
  have hall := allRange_spec hok
  intro i hi
  have h := hall i (Nat.zero_le _) (by simpa using hi)
  simpa only [Bool.and_eq_true, beq_iff_eq] using h

theorem checkLUChunk_spec {n lo len : ℕ} (uShifted : BTree ℕ)
    (aRowOf : ℕ → ℕ) (lqSlice : BTree (BTree ℕ × ℕ))
    (hok : checkLUChunk n (hiMaskFast n 48) uShifted lo len aRowOf lqSlice = true) :
    ∀ (off : ℕ) (_ : off < len),
      checkLURow n (hiMaskFast n 48) uShifted (lo + off)
        (lqSlice.getD (.leaf [], 0) off).1 (aRowOf off) (lqSlice.getD (.leaf [], 0) off).2 = true := by
  have hall := allRange_spec hok
  intro off hoff
  exact hall off (Nat.zero_le _) (by simpa using hoff)

/-- Main packed-Nat LU → `scheduledChart` bridge theorem! -/
theorem scheduledChart_of_packed_LU {n : ℕ} (hn : n ≤ 2048)
    (columns : Fin n → Fin n → M31)
    (uShifted : BTree ℕ) (hU : checkUShifted n (hiMaskFast n 32) uShifted = true)
    (aRow : Fin n → ℕ)
    (hAtop : ∀ i : Fin n, aRow i >>> (80 * n) = 0)
    (hAhi : ∀ i : Fin n, aRow i &&& hiMaskFast n 32 = 0)
    (hAeq : ∀ i j : Fin n, ((slot (aRow i) j.val : ℕ) : M31) = columns j i)
    (hRowLU : ∀ i : Fin n, ∃ (lRow : BTree ℕ) (qP : ℕ),
      checkLURow n (hiMaskFast n 48) uShifted i.val lRow (aRow i) qP = true) :
    PTOP.EndLink.scheduledChart columns := by
  rw [AspisRefine.CompleteV2Guard.scheduledChart_iff_det_leading_ne_zero]
  rcases checkUShifted_spec uShifted hU with ⟨hUtop, hUhi, hUdiag⟩
  have hn16 : n < 2 ^ 16 := by omega
  have hhi32 : hiMaskFast n 32 = hiMask n 32 := hiMaskFast_eq hn16 32
  have hhi48 : hiMaskFast n 48 = hiMask n 48 := hiMaskFast_eq hn16 48
  choose lRow qP hLUrow using hRowLU
  let A : Matrix (Fin n) (Fin n) M31 := Matrix.of fun i j => columns j i
  let L : Matrix (Fin n) (Fin n) M31 :=
    Matrix.of fun i k => if k.val ≤ i.val then (((lRow i).getD 0 k.val : ℕ) : M31) else 0
  let U : Matrix (Fin n) (Fin n) M31 :=
    Matrix.of fun k j => ((slot (uShifted.getD 0 k.val <<< (80 * k.val)) j.val : ℕ) : M31)
  have hALU : A = L * U := by
    ext i j
    simp only [A, L, U, Matrix.of_apply, Matrix.mul_apply]
    have hrow := hLUrow i
    unfold checkLURow at hrow
    simp only [Bool.and_eq_true, beq_iff_eq] at hrow
    rcases hrow with ⟨⟨⟨⟨_, hLall⟩, hQtop⟩, hQhi⟩, hsum_eq⟩
    have hLlt : ∀ k : Fin (i.val + 1), (lRow i).getD 0 k.val < 2 ^ 31 := by
      intro k
      have h := allRange_spec hLall k.val (Nat.zero_le _) (by simpa using k.isLt)
      simpa using h
    rw [sumRange_eq_fin _ 0 (i.val + 1) (by omega)] at hsum_eq
    have hLHS : (∑ k : Fin (i.val + 1),
        if (lRow i).getD 0 (0 + k.val) = 0 then 0
        else (lRow i).getD 0 (0 + k.val) * (uShifted.getD 0 (0 + k.val) <<< (80 * (0 + k.val)))) =
        packFin (fun col : Fin n =>
          ∑ k : Fin (i.val + 1),
            (lRow i).getD 0 k.val * slot (uShifted.getD 0 k.val <<< (80 * k.val)) col.val) := by
      calc _ = ∑ k : Fin (i.val + 1),
              (lRow i).getD 0 k.val * (uShifted.getD 0 k.val <<< (80 * k.val)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Nat.zero_add]
            by_cases hv : (lRow i).getD 0 k.val = 0
            · simp [hv]
            · simp [hv]
        _ = ∑ k : Fin (i.val + 1),
              packFin (fun col : Fin n =>
                (lRow i).getD 0 k.val * slot (uShifted.getD 0 k.val <<< (80 * k.val)) col.val) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hk : k.val < n := by omega
            have hpack := (packFin_slot (n := n) _ (hUtop ⟨k.val, hk⟩)).symm
            conv_lhs => rw [hpack]
            exact packFin_mul_left _ _
        _ = _ := packFin_sum Finset.univ _
    have hRHS : aRow i + AspisG36.PackedCore.P * qP i =
        packFin (fun col : Fin n => slot (aRow i) col.val + AspisG36.PackedCore.P * slot (qP i) col.val) := by
      have hA := packFin_slot (n := n) (aRow i) (hAtop i)
      have hQ := packFin_slot (n := n) (qP i) hQtop
      conv_lhs => rw [← hA, ← hQ]
      rw [packFin_mul_left, packFin_add]
    have hLHS_lt : ∀ col : Fin n,
        ∑ k : Fin (i.val + 1),
          (lRow i).getD 0 k.val * slot (uShifted.getD 0 k.val <<< (80 * k.val)) col.val < 2 ^ 80 := by
      intro col
      have hterm : ∀ k : Fin (i.val + 1),
          (lRow i).getD 0 k.val * slot (uShifted.getD 0 k.val <<< (80 * k.val)) col.val < 2 ^ 63 := by
        intro k
        have hk : k.val < n := by omega
        have h1 := hLlt k
        have h2 := slot_lt_of_hiMask (by omega) _ (hhi32 ▸ hUhi ⟨k.val, hk⟩) col
        calc _ < 2 ^ 31 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
          _ = 2 ^ 63 := by norm_num
      have hsum : _ ≤ ∑ _k : Fin (i.val + 1), 2 ^ 63 :=
        Finset.sum_le_sum fun k _ => Nat.le_of_lt (hterm k)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
      calc _ ≤ (i.val + 1) * 2 ^ 63 := hsum
        _ ≤ 2048 * 2 ^ 63 := Nat.mul_le_mul_right _ (by omega)
        _ < 2 ^ 80 := by norm_num
    have hRHS_lt : ∀ col : Fin n,
        slot (aRow i) col.val + AspisG36.PackedCore.P * slot (qP i) col.val < 2 ^ 80 := by
      intro col
      have h1 := slot_lt_of_hiMask (by omega) _ (hhi32 ▸ hAhi i) col
      have h2 := slot_lt_of_hiMask (by omega) _ (hhi48 ▸ hQhi) col
      have hP : AspisG36.PackedCore.P < 2 ^ 31 := by decide
      have hm : AspisG36.PackedCore.P * slot (qP i) col.val < 2 ^ 31 * 2 ^ 48 :=
        Nat.mul_lt_mul_of_lt_of_lt hP h2
      calc _ < 2 ^ 32 + 2 ^ 31 * 2 ^ 48 := Nat.add_lt_add h1 hm
        _ < 2 ^ 80 := by norm_num
    rw [hLHS, hRHS] at hsum_eq
    have hnat := packFin_injective hLHS_lt hRHS_lt hsum_eq j
    have hcast := congrArg (fun m : ℕ => (m : M31)) hnat
    have hP0 : ((AspisG36.PackedCore.P : ℕ) : M31) = 0 := ZMod.natCast_self FieldInstance54.P
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, hP0, zero_mul, add_zero] at hcast
    rw [← hAeq i j, ← hcast]
    -- Match `Fin (i.val + 1)` sum with `Fin n` sum where `k > i` terms are `0`
    have hfilt : ∑ k : Fin n,
        (if k.val ≤ i.val then (((lRow i).getD 0 k.val : ℕ) : M31) else 0) *
          ((slot (uShifted.getD 0 k.val <<< (80 * k.val)) j.val : ℕ) : M31) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < i.val + 1),
          (((lRow i).getD 0 k.val : ℕ) : M31) *
            ((slot (uShifted.getD 0 k.val <<< (80 * k.val)) j.val : ℕ) : M31) := by
      rw [← Finset.sum_filter_of_ne (p := fun k : Fin n => k.val < i.val + 1)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hle : k.val ≤ i.val := by have := (Finset.mem_filter.mp hk).2; omega
        rw [if_pos hle]
      · intro k _ hne
        by_contra hnot
        have hgt : ¬ k.val ≤ i.val := by omega
        exact hne (by rw [if_neg hgt, zero_mul])
    rw [hfilt]
    refine Finset.sum_bij (fun (k : Fin (i.val + 1)) _ => (⟨k.val, by omega⟩ : Fin n))
      (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun b hb => ⟨⟨b.val, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hL_zero : ∀ i j : Fin n, i.val < j.val → L i j = 0 := by
    intro i j hij; simp only [L, Matrix.of_apply, if_neg (show ¬ j.val ≤ i.val by omega)]
  have hL_diag : ∀ i : Fin n, L i i = 1 := by
    intro i
    have hrow := hLUrow i
    unfold checkLURow at hrow
    simp only [Bool.and_eq_true, beq_iff_eq] at hrow
    simp only [L, Matrix.of_apply, le_refl, ↓reduceIte, hrow.1.1.1.1, Nat.cast_one]
  have hU_zero : ∀ i j : Fin n, j.val < i.val → U i j = 0 := by
    intro i j hij
    simp only [U, Matrix.of_apply, slot_shiftLeft_lt _ _ _ hij, Nat.cast_zero]
  have hU_diag : ∀ i : Fin n, U i i ≠ 0 := by
    intro i
    simp only [U, Matrix.of_apply]
    rcases hUdiag i with ⟨hpos, hlt⟩
    intro h0
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hlt] at hval
    omega
  intro m hm
  exact leading_det_ne_zero_of_LU A L U hALU hL_zero hL_diag hU_zero hU_diag m hm

/-- Same packed-Nat LU certificate proves `A.det ≠ 0` for any `n × n` `M31` matrix `A`. -/
theorem det_ne_zero_of_packed_LU {n : ℕ} (hn : n ≤ 2048)
    (A : Matrix (Fin n) (Fin n) M31)
    (uShifted : BTree ℕ) (hU : checkUShifted n (hiMaskFast n 32) uShifted = true)
    (aRow : Fin n → ℕ)
    (hAtop : ∀ i : Fin n, aRow i >>> (80 * n) = 0)
    (hAhi : ∀ i : Fin n, aRow i &&& hiMaskFast n 32 = 0)
    (hAeq : ∀ i j : Fin n, ((slot (aRow i) j.val : ℕ) : M31) = A i j)
    (hRowLU : ∀ i : Fin n, ∃ (lRow : BTree ℕ) (qP : ℕ),
      checkLURow n (hiMaskFast n 48) uShifted i.val lRow (aRow i) qP = true) :
    A.det ≠ 0 := by
  have hsc := scheduledChart_of_packed_LU hn (fun j i => A i j) uShifted hU aRow hAtop hAhi hAeq hRowLU
  rw [AspisRefine.CompleteV2Guard.scheduledChart_iff_det_leading_ne_zero] at hsc
  exact hsc n le_rfl

/-! ## 6. Generic packed masked linear combination and `QM31` step lemmas -/

theorem packed_lincomb_mod_P {n m : ℕ} (hm : m ≤ 2048)
    (c : Fin m → ℕ) (hc : ∀ r, c r < 2 ^ 31)
    (X : Fin m → ℕ) (hXtop : ∀ r, X r >>> (80 * n) = 0)
    (hXhi : ∀ r, X r &&& hiMask n 32 = 0)
    (p : Fin m → Fin n → Bool)
    (Y Q : ℕ)
    (hYtop : Y >>> (80 * n) = 0) (hYhi : Y &&& hiMask n 32 = 0)
    (hQtop : Q >>> (80 * n) = 0) (hQhi : Q &&& hiMask n 48 = 0)
    (heq : (∑ r : Fin m, c r * (X r &&& selectMask (p r))) = Y + AspisG36.PackedCore.P * Q) :
    ∀ j : Fin n,
      ∑ r : Fin m, ((c r : ℕ) : M31) * (if p r j then ((slot (X r) j.val : ℕ) : M31) else 0) =
        ((slot Y j.val : ℕ) : M31) := by
  have hMtop : ∀ r : Fin m, (X r &&& selectMask (p r)) >>> (80 * n) = 0 := by
    intro r
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.zero_testBit]
    have hx0 : (X r >>> (80 * n)).testBit b = false := by rw [hXtop r]; simp
    rw [Nat.testBit_shiftRight] at hx0
    rw [hx0, Bool.false_and]
  have hLHS : (∑ r : Fin m, c r * (X r &&& selectMask (p r))) =
      packFin (fun j : Fin n => ∑ r : Fin m, c r * (if p r j then slot (X r) j.val else 0)) := by
    calc ∑ r : Fin m, c r * (X r &&& selectMask (p r))
        = ∑ r : Fin m, packFin (fun j : Fin n => c r * (if p r j then slot (X r) j.val else 0)) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← packFin_slot (n := n) _ (hMtop r), packFin_mul_left]
          congr 1; funext j; rw [slot_land_selectMask]
      _ = packFin (fun j : Fin n => ∑ r : Fin m, c r * (if p r j then slot (X r) j.val else 0)) :=
          packFin_sum Finset.univ _
  have hRHS : Y + AspisG36.PackedCore.P * Q =
      packFin (fun j : Fin n => slot Y j.val + AspisG36.PackedCore.P * slot Q j.val) := by
    have hY := packFin_slot (n := n) Y hYtop
    have hQ := packFin_slot (n := n) Q hQtop
    conv_lhs => rw [← hY, ← hQ]
    rw [packFin_mul_left, packFin_add]
  have hLHS_lt : ∀ j : Fin n,
      ∑ r : Fin m, c r * (if p r j then slot (X r) j.val else 0) < 2 ^ 80 := by
    intro j
    have hterm : ∀ r : Fin m, c r * (if p r j then slot (X r) j.val else 0) < 2 ^ 63 := by
      intro r
      have h1 := hc r
      have h2 : (if p r j then slot (X r) j.val else 0) < 2 ^ 32 := by
        split_ifs
        · exact slot_lt_of_hiMask (by omega) _ (hXhi r) j
        · positivity
      calc c r * (if p r j then slot (X r) j.val else 0)
          < 2 ^ 31 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
        _ = 2 ^ 63 := by norm_num
    have hsum : ∑ r : Fin m, c r * (if p r j then slot (X r) j.val else 0) ≤
        ∑ _r : Fin m, 2 ^ 63 :=
      Finset.sum_le_sum fun r _ => Nat.le_of_lt (hterm r)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    calc ∑ r : Fin m, c r * (if p r j then slot (X r) j.val else 0)
        ≤ m * 2 ^ 63 := hsum
      _ ≤ 2048 * 2 ^ 63 := Nat.mul_le_mul_right _ hm
      _ < 2 ^ 80 := by norm_num
  have hRHS_lt : ∀ j : Fin n, slot Y j.val + AspisG36.PackedCore.P * slot Q j.val < 2 ^ 80 := by
    intro j
    have h1 := slot_lt_of_hiMask (by omega) _ hYhi j
    have h2 := slot_lt_of_hiMask (by omega) _ hQhi j
    have hP : AspisG36.PackedCore.P < 2 ^ 31 := by decide
    have hm' : AspisG36.PackedCore.P * slot Q j.val < 2 ^ 31 * 2 ^ 48 :=
      Nat.mul_lt_mul_of_lt_of_lt hP h2
    calc slot Y j.val + AspisG36.PackedCore.P * slot Q j.val
        < 2 ^ 32 + 2 ^ 31 * 2 ^ 48 := Nat.add_lt_add h1 hm'
      _ < 2 ^ 80 := by norm_num
  rw [hLHS, hRHS] at heq
  intro j
  have hnat := packFin_injective hLHS_lt hRHS_lt heq j
  have hcast := congrArg (fun k : ℕ => (k : M31)) hnat
  have hP0 : ((AspisG36.PackedCore.P : ℕ) : M31) = 0 := ZMod.natCast_self FieldInstance54.P
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, hP0, zero_mul, add_zero] at hcast
  refine Eq.trans ?_ hcast
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

theorem packed_maskedDot_mod_P {n : ℕ} (hn : n ≤ 2 ^ 15)
    (ts : List (ℕ × ℕ × ℕ)) (ps : List (ℕ → Bool))
    (hlen : ts.length = ps.length) (hm : ts.length ≤ 2048)
    (hc : ∀ r : Fin ts.length, (ts.get r).1 < 2 ^ 31)
    (hXtop : ∀ r : Fin ts.length, (ts.get r).2.1 >>> (80 * n) = 0)
    (hXhi : ∀ r : Fin ts.length, (ts.get r).2.1 &&& hiMaskFast n 32 = 0)
    (hM : ∀ r : Fin ts.length, (ts.get r).2.2 = selectMaskFast n (ps.get ⟨r.val, hlen ▸ r.isLt⟩))
    (Y Q : ℕ)
    (hYtop : Y >>> (80 * n) = 0) (hYhi : Y &&& hiMaskFast n 32 = 0)
    (hQtop : Q >>> (80 * n) = 0) (hQhi : Q &&& hiMaskFast n 48 = 0)
    (heq : maskedDot ts 0 = Y + AspisG36.PackedCore.P * Q) :
    ∀ j : Fin n,
      ∑ r : Fin ts.length,
        (((ts.get r).1 : ℕ) : M31) *
          (if ps.get ⟨r.val, hlen ▸ r.isLt⟩ j.val then ((slot (ts.get r).2.1 j.val : ℕ) : M31) else 0) =
        ((slot Y j.val : ℕ) : M31) := by
  have hn16 : n < 2 ^ 16 := by omega
  rw [hiMaskFast_eq hn16 32] at hXhi hYhi
  rw [hiMaskFast_eq hn16 48] at hQhi
  have heq' : (∑ r : Fin ts.length,
      (ts.get r).1 * ((ts.get r).2.1 &&& selectMask (fun j : Fin n => ps.get ⟨r.val, hlen ▸ r.isLt⟩ j.val))) =
      Y + AspisG36.PackedCore.P * Q := by
    rw [← heq, maskedDot_eq_sum_fin]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hM r, selectMaskFast_eq hn]
  exact packed_lincomb_mod_P hm (fun r => (ts.get r).1) hc (fun r => (ts.get r).2.1)
    hXtop hXhi (fun r j => ps.get ⟨r.val, hlen ▸ r.isLt⟩ j.val)
    Y Q hYtop hYhi hQtop hQhi heq'

theorem qMulCoeff_lt_P (z : QNat4) (l lp : ℕ) : qMulCoeff z l lp < AspisG36.PackedCore.P := by
  unfold qMulCoeff
  have hP : 0 < AspisG36.PackedCore.P := by decide
  match l, lp with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    exact Nat.mod_lt _ hP
  | l, lp =>
    split <;> first | exact Nat.mod_lt _ hP | exact hP

theorem qMulCoeff_sum_eq (z : QNat4) (w : QM31) (l : Fin 4) :
    ∑ lp : Fin 4, ((qMulCoeff z l.val lp.val : ℕ) : M31) * limb w lp =
      limb (qNatToQM31 z * w) l := by
  have hmod : ∀ u : ℕ, ((u % 2147483647 : ℕ) : M31) = (u : M31) := fun u => by
    change ((u % FieldInstance54.P : ℕ) : ZMod FieldInstance54.P) = (u : ZMod FieldInstance54.P)
    exact ZMod.natCast_mod u FieldInstance54.P
  have hneg : ∀ u : ℕ, (((2147483647 - u % 2147483647) % 2147483647 : ℕ) : M31) = -(u : M31) := by
    intro u
    rw [hmod]
    have hle : u % 2147483647 ≤ 2147483647 := Nat.le_of_lt (Nat.mod_lt u (by decide))
    rw [Nat.cast_sub hle, hmod]
    have hP0 : ((2147483647 : ℕ) : M31) = 0 := ZMod.natCast_self FieldInstance54.P
    rw [hP0, zero_sub]
  have hadd : ∀ u v : ℕ, (((u % 2147483647 + v % 2147483647) % 2147483647 : ℕ) : M31) =
      (u : M31) + (v : M31) := by
    intro u v; rw [hmod, Nat.cast_add, hmod, hmod]
  have hsub : ∀ u v : ℕ, (((u % 2147483647 + (2147483647 - v % 2147483647)) % 2147483647 : ℕ) : M31) =
      (u : M31) - (v : M31) := by
    intro u v
    rw [hmod, Nat.cast_add, hmod]
    have hle : v % 2147483647 ≤ 2147483647 := Nat.le_of_lt (Nat.mod_lt v (by decide))
    rw [Nat.cast_sub hle, hmod]
    have hP0 : ((2147483647 : ℕ) : M31) = 0 := ZMod.natCast_self FieldInstance54.P
    rw [hP0, zero_sub, sub_eq_add_neg]
  have hw : w = qm31Equiv ⟨w.re.re, w.re.im, w.im.re, w.im.im⟩ := by
    cases w with | mk wr wi => cases wr; cases wi; rfl
  have hz : qNatToQM31 z = qm31Equiv ⟨(z.1 : M31), (z.2.1 : M31), (z.2.2.1 : M31), (z.2.2.2 : M31)⟩ := rfl
  have h0 : (0 : Fin 4).val = 0 := rfl
  have h1 : (1 : Fin 4).val = 1 := rfl
  have h2 : (2 : Fin 4).val = 2 := rfl
  have h3 : (3 : Fin 4).val = 3 := rfl
  rw [Fin.sum_univ_four]
  fin_cases l <;>
    (simp only [h0, h1, h2, h3, qMulCoeff, AspisG36.PackedCore.P];
     simp only [hneg, hsub, hadd, hmod];
     (conv_rhs => rw [hz, hw, ← map_mul qm31Equiv, qm31Equiv_limb]);
     simp [QRing.limb, QRing.mul_a0, QRing.mul_a1, QRing.mul_a2, QRing.mul_a3, limb];
     ring)

end AspisG36.PackedGeneric
