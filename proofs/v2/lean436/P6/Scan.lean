import P5.Rate
import Mathlib.Data.Nat.Choose.Bounds

open Finset
open scoped Classical
noncomputable section
namespace V2.Sound.RO

variable {I : Type} [Fintype I]

omit [Fintype I] in
theorem short_collect (n : ℕ) (x : Fin n → I) (s : Finset I) (hs : s.card ≤ 21)
    (h : (collect n x s).card ≠ 21) :
    (collect n x s).card ≤ 20 ∧ s ⊆ collect n x s ∧ ∀ i, x i ∈ collect n x s := by
  induction n generalizing s with
  | zero =>
    rw [collect] at h ⊢
    exact ⟨by omega,Subset.rfl,fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [collect] at h ⊢
    split at h
    · contradiction
    rename_i ne
    rw [if_neg ne]
    obtain ⟨small,sub,mem⟩ := ih (Fin.tail x) (insert (x 0) s)
      ((card_insert_le _ _).trans (by omega)) h
    refine ⟨small,(subset_insert _ _).trans sub,?_⟩
    intro i
    exact Fin.cases (sub (mem_insert_self _ _)) mem i

attribute [local irreducible] collect

theorem short_scan (h : 20 ≤ Fintype.card I) :
    prob (event fun x : Fin 64 → I => chooseSet x = none) ≤
      (Nat.choose (Fintype.card I) 20 : ℚ) * ((20:ℚ)/Fintype.card I)^64 := by
  let pools := (univ : Finset I).powersetCard 20
  have size : pools.card = Nat.choose (Fintype.card I) 20 := by
    simp only [pools,card_powersetCard,card_univ]
  rw [← size]
  apply charge pools (fun t => Fintype.piFinset (fun _ : Fin 64 => t))
  · intro x hx
    have ne : (collect 64 x ∅).card ≠ 21 := by
      intro e
      rw [occurs,chooseSet] at hx
      simp only [dif_pos e,reduceCtorEq] at hx
    obtain ⟨le,_,all⟩ := short_collect 64 x ∅ (by simp) ne
    obtain ⟨t,sub,ht,sz⟩ := exists_subsuperset_card_eq (subset_univ _) le
      (by rw [card_univ]; exact h)
    exact ⟨t,mem_powersetCard.mpr ⟨ht,sz⟩,Fintype.mem_piFinset.mpr fun i => sub (all i)⟩
  · intro t ht
    rw [prob,Fintype.card_piFinset,Fintype.card_pi_const,prod_const,card_univ,
        Fintype.card_fin,(mem_powersetCard.mp ht).2,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,div_pow]

theorem scan_abort :
    prob (event fun x : Fin 64 → Line₁ => chooseSet x = none) ≤ Rate.scan := by
  have arith : ∀ (n : ℕ), n = 2097152 →
      (Nat.choose n 20 : ℚ) * ((20 : ℚ) / n) ^ 64 ≤ Rate.scan := by
    intro n hn
    apply (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div (α := ℚ) 20 n)
      (by positivity)).trans
    rw [hn]
    have fac : (2 : ℚ) ^ 60 ≤ (Nat.factorial 20 : ℚ) := by
      norm_num [Nat.factorial]
    apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
      (by positivity) (by positivity) fac) (by positivity)).trans
    unfold Rate.scan
    have h1 : ((2097152 : ℕ) : ℚ) = (2 : ℚ) ^ 21 := by norm_num
    have h2 : (20 : ℚ) = (2 : ℚ) ^ 2 * 5 := by norm_num
    rw [h1, h2]
    have step : ∀ (a b : ℚ), 0 < a →
        (a ^ 21) ^ 20 / a ^ 60 * ((a ^ 2 * b) / a ^ 21) ^ 64 = b ^ 64 / a ^ 856 := by
      intro a b ha
      have ha' : a ≠ 0 := ha.ne'
      rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      field_simp
      rw [← pow_add, ← pow_add, mul_comm (b ^ 64)]
    rw [step 2 5 (by norm_num)]
    have h5 : (5 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 177 := by
      have h4 : (5 : ℚ) ^ 4 ≤ (2 : ℚ) ^ 11 := by norm_num
      have h16 : ((5 : ℚ) ^ 4) ^ 16 ≤ ((2 : ℚ) ^ 11) ^ 16 := pow_le_pow_left₀ (by positivity) h4 16
      rw [← pow_mul, ← pow_mul] at h16
      exact h16.trans (pow_le_pow_right₀ (by norm_num) (by decide))
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    rw [show (856 : ℕ) = 177 + 679 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right h5 (by positivity)
  have cardProd (a b : ℕ) : Fintype.card (Fin a × Fin b) = a * b := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have sz : Fintype.card Line₁ = 2097152 := cardProd 524288 4
  exact (short_scan (by rw [sz]; decide)).trans (arith _ sz)

#print axioms short_collect
#print axioms short_scan
#print axioms scan_abort
end V2.Sound.RO
