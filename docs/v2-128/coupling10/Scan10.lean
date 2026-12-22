import Count10

noncomputable section
namespace V2.Coupling.R3.Count
open Sound Sound.RO
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 350000
attribute [local irreducible] Nat.choose Nat.descFactorial

theorem ratio (n : ℕ) :
    n.choose 10 * (n-20)^11 ≤ n.choose 21 * (Nat.choose 21 11 * Nat.factorial 11) := by
  have h (m : ℕ) (hm : m ≤ 11) : (n-20)^m ≤ (n-10).descFactorial m := by
    induction m with
    | zero => rw [Nat.descFactorial_zero,pow_zero]
    | succ m ih =>
      rw [pow_succ',Nat.descFactorial_succ]
      exact Nat.mul_le_mul (by omega) (ih (by omega))
  have e : Nat.choose 21 11 = Nat.choose 21 10 := Nat.choose_symm (by decide : 10 ≤ 21)
  rw [e,← mul_assoc,Nat.choose_mul (by decide : 10 ≤ 21),mul_assoc,mul_comm _ (Nat.factorial 11)]
  apply Nat.mul_le_mul_left
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact h 11 le_rfl

theorem scan {I : Type} [Fintype I] [Nonempty I] [Nonempty (Picked I)]
    (E : Picked I → Prop) (n : ℕ) (hn : Fintype.card I = n) (lt : 20 < n)
    (bound : (event E).card ≤ n.choose 10 * (6400*n)) :
    (prob (event fun x => ∃ y, chooseSet x = some y ∧ E y) : ℝ) ≤
    (Nat.choose 21 11 * Nat.factorial 11 : ℕ) * (6400*(n:ℝ)) / ((n:ℝ)-20)^11 := by
  have h := Sound.RO.transfer scan_density E
  rw [one_mul] at h
  have eq : Fintype.card (Picked I) = n.choose 21 := by
    rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ,hn]
  refine le_trans (Rat.cast_le.mpr h) ?_
  rw [prob,eq,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  have pos : 0 < (n.choose 21 : ℝ) := by exact_mod_cast Nat.choose_pos lt
  have dn : (20:ℝ) < n := by exact_mod_cast lt
  rw [div_le_div_iff₀ pos (pow_pos (sub_pos.mpr dn) _),
    ← Nat.cast_ofNat (R := ℝ) (n := 20), ← Nat.cast_sub (by omega : 20 ≤ n)]
  have fin : (event E).card * (n-20)^11 ≤
      (Nat.choose 21 11 * Nat.factorial 11) * (6400*n) * n.choose 21 := by
    refine (Nat.mul_le_mul_right _ bound).trans ?_
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right (6400*n) (ratio n)).trans (by apply le_of_eq; ring)
  exact_mod_cast fin

theorem uniform {I : Type} [Fintype I] [Nonempty I] [Nonempty (Picked I)]
    (E : Picked I → Prop) (hn : Fintype.card I = 2097152)
    (bound : (event E).card ≤ Nat.choose 2097152 10 * (6400*2097152)) :
    (prob (event fun x => ∃ y, chooseSet x = some y ∧ E y) : ℝ) ≤ single := by
  simpa only [Nat.cast_ofNat,single] using scan E 2097152 hn (by decide) bound

#print axioms ratio
#print axioms scan
#print axioms uniform
end V2.Coupling.R3.Count
