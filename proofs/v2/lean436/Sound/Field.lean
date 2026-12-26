import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.RingTheory.AdjoinRoot

open Polynomial
namespace V2.Sound

def p : ℕ := 2^31 - 1

-- The Lucas–Lehmer test at exponent 31 uses 29 modular steps.
theorem prime_p : Nat.Prime p := by
  apply lucas_lehmer_sufficiency 31 (by decide)
  norm_num

instance : Fact p.Prime := ⟨prime_p⟩
abbrev M := ZMod p
noncomputable def quintic : M[X] := X^5 - X - C 6
abbrev F := AdjoinRoot quintic

theorem quotient_card {K : Type} [Field K] {f : K[X]} (hf : f ≠ 0) :
    Nat.card (AdjoinRoot f) = Nat.card K ^ f.natDegree := by
  letI := Module.Finite.of_basis (AdjoinRoot.powerBasis hf).basis
  rw [Module.natCard_eq_pow_finrank (K := K), (AdjoinRoot.powerBasis hf).finrank,
    AdjoinRoot.powerBasis_dim]

theorem degree_f : quintic.natDegree = 5 := by
  rw [quintic, natDegree_sub_C, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X, natDegree_X_pow]
  decide

theorem card_f : Nat.card F = p^5 := by
  have hn : quintic ≠ 0 := fun h => by simpa [h] using degree_f
  have cardM (n : ℕ) [NeZero n] : Nat.card (ZMod n) = n :=
    Nat.card_eq_fintype_card.trans (ZMod.card n)
  exact (quotient_card hn).trans (congrArg₂ (fun a b : ℕ => a ^ b) (cardM p) degree_f)

noncomputable def quadratic (K : Type) [Field K] : K[X] := X^2 - C (-1)

theorem quadratic_irred {K : Type} [Field K] (h : Nat.card K = p^5) :
    Irreducible (quadratic K) := by
  have hp : p ≡ 3 [MOD 4] := by decide
  have hm : Nat.card K % 4 = 3 := by
    rw [h]
    exact (hp.pow 5).trans (by decide : 3^5 ≡ 3 [MOD 4])
  haveI : Finite K := Nat.finite_of_card_ne_zero (by omega)
  letI := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at hm
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro y hy
  exact FiniteField.isSquare_neg_one_iff.mp ⟨y, by rw [← sq, hy]⟩ hm

abbrev G [Fact (Irreducible quintic)] := AdjoinRoot (quadratic F)

/-- The two gcd tests for this hypothesis are in CA §1.1 and ca_bound.py. -/
theorem tower (h : Irreducible quintic) :
    letI : Fact (Irreducible quintic) := ⟨h⟩
    Irreducible (quadratic F) ∧ Nat.card G = p^10 := by
  letI : Fact (Irreducible quintic) := ⟨h⟩
  have hg := quadratic_irred card_f
  refine ⟨hg, ?_⟩
  rw [quotient_card hg.ne_zero, card_f, quadratic, natDegree_sub_C, natDegree_X_pow,
    ← pow_mul]

theorem quadratic_eq (K : Type) [Field K] : quadratic K = X^2 + 1 := by
  simp [quadratic]

#print axioms quadratic_eq
#print axioms prime_p
#print axioms card_f
#print axioms tower
end V2.Sound
