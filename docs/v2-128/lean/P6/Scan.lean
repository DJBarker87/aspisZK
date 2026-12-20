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
  have sz : Fintype.card Line₁ = 2097152 := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  apply (short_scan (by rw [sz]; decide)).trans
  rw [sz]
  apply (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div (α := ℚ) 20 2097152)
    (by positivity)).trans
  have fac : (2:ℚ)^60 ≤ (Nat.factorial 20 : ℚ) := by
    exact_mod_cast (by decide : 2^60 ≤ Nat.factorial 20)
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
    (by positivity) (by positivity) fac) (by positivity)).trans
  unfold Rate.scan
  rw [show 679 = 16 * 42 + 7 by decide,pow_add,pow_mul]
  norm_num

#print axioms short_collect
#print axioms short_scan
#print axioms scan_abort
end V2.Sound.RO
