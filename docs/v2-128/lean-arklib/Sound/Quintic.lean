import Sound.Powers
import Mathlib.Algebra.CharP.Algebra

open Polynomial
namespace V2.Sound

private theorem exponent_identity : (2:ℕ)^62 + 1 = 2^32 + p^2 := by
  have h : (2:ℕ)^31 = p + 1 := (Nat.sub_add_cancel (one_le_pow₀ (by decide))).symm
  rw [show 62 = 31*2 by decide, show 32 = 31+1 by decide, pow_mul, pow_succ 2 31, h]
  ring

private theorem no_small_root {K : Type} [Field K] [CharP K p]
    (x : K) (hx : x^5 = x+6) (size : Nat.card K = p ∨ Nat.card K = p^2) : False := by
  have hn : Nat.card K ≠ 0 := by
    rcases size with h|h
    · exact h ▸ prime_p.ne_zero
    · rw [h]; exact pow_ne_zero _ prime_p.ne_zero
  letI : Finite K := Nat.finite_of_card_ne_zero hn
  letI := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at size
  have he : x^(p^2 : ℕ) = x := by
    rcases size with h|h
    · rw [← h]; exact FiniteField.pow_card_pow 2 x
    · rw [← h]; exact FiniteField.pow_card x
  apply Certificate.powers x hx
  by_cases hz : x = 0
  · rw [hz, zero_pow (by positivity), zero_pow (by positivity)]
  apply mul_right_cancel₀ hz
  rw [← pow_succ, exponent_identity, pow_add, he]

theorem quintic_irreducible : Irreducible quintic := by
  have hn : quintic ≠ 0 := fun h => by simpa [h] using degree_f
  have hu : ¬ IsUnit quintic := fun h => by
    have e := natDegree_eq_zero_of_isUnit h
    rw [degree_f] at e
    contradiction
  apply (Polynomial.irreducible_iff_lt_natDegree_lt hn hu).mpr
  intro q mq size dvd
  rw [Finset.mem_Ioc, degree_f] at size
  have nu : ¬ IsUnit q := fun h => size.1.ne' (natDegree_eq_zero_of_isUnit h)
  obtain ⟨r,hr,dr⟩ := WfDvdMonoid.exists_irreducible_factor nu mq.ne_zero
  have lr := natDegree_le_of_dvd dr mq.ne_zero
  have pr := hr.natDegree_pos
  have small : r.natDegree = 1 ∨ r.natDegree = 2 := by omega
  letI : Fact (Irreducible r) := ⟨hr⟩
  letI : CharP (AdjoinRoot r) p :=
    charP_of_injective_algebraMap (algebraMap M (AdjoinRoot r)).injective p
  have root : aeval (AdjoinRoot.root r) quintic = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact dr.trans dvd
  simp only [quintic, map_sub, map_pow, aeval_X, map_ofNat] at root
  apply no_small_root (AdjoinRoot.root r) (by
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp root))
  rw [quotient_card hr.ne_zero, Nat.card_eq_fintype_card, ZMod.card]
  rcases small with h|h
  · exact Or.inl (by rw [h, pow_one])
  · exact Or.inr (by rw [h])

instance quinticFact : Fact (Irreducible quintic) := ⟨quintic_irreducible⟩

theorem field_tower : Irreducible (quadratic F) ∧ Nat.card G = p^10 :=
  tower quintic_irreducible

#print axioms quintic_irreducible
#print axioms field_tower
end V2.Sound
