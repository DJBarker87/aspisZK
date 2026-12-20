import F2NightDenseWitness

/-! Count the tests and work reached in the literal normalization branches. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

open CompPoly CompPoly.GuruswamiSudan

structure NormalizationWork where
  zeroTests : Nat
  divisions : Nat
  monomialVisits : Nat

def noNormalization : NormalizationWork := ⟨0, 0, 0⟩

variable {K : Type} [Field K] [BEq K] [LawfulBEq K] [DecidableEq K]

def normalizeMetered (basis : Array CBivariate.Monomial) (v : Array K) :
    Option (CBivariate K) × NormalizationWork :=
  match firstNonzeroIndex? v with
  | none => (none, ⟨v.size, 0, 0⟩)
  | some i =>
    let pivot := v.getD i 0
    if pivot == 0 then
      (none, ⟨i + 2, 0, 0⟩)
    else
      (some (interpolationPolynomialOnBasis basis (v.map fun c => c / pivot)),
        ⟨i + 2, v.size, basis.size⟩)

attribute [local irreducible] interpolationPolynomialOnBasis

theorem normalizeMetered_spec (basis : Array CBivariate.Monomial) (v : Array K) :
    let out := normalizeMetered basis v
    out.1 = normalizeInterpolationPolynomialOnBasis? basis v ∧
      out.2.zeroTests ≤ v.size + 1 ∧ out.2.divisions ≤ v.size ∧
      out.2.monomialVisits ≤ basis.size := by
  unfold normalizeMetered normalizeInterpolationPolynomialOnBasis? normalizeVector?
  cases h : firstNonzeroIndex? v with
  | none =>
    exact ⟨rfl, Nat.le_add_right _ _, Nat.zero_le _, Nat.zero_le _⟩
  | some i =>
    have hi : i < v.size := by
      have hmem := List.mem_of_find?_eq_some h
      exact List.mem_range.mp hmem
    by_cases hp : (v.getD i 0 == 0) = true
    · simp only [hp, ite_true]
      exact ⟨True.intro, by omega, Nat.zero_le _, Nat.zero_le _⟩
    · simp only [hp, Bool.false_eq_true, ite_false]
      exact ⟨True.intro, by omega, Nat.le_refl _, Nat.le_refl _⟩

theorem normalizeMetered_refusal (basis : Array CBivariate.Monomial) (v : Array K)
    (h : firstNonzeroIndex? v = none) :
    normalizeMetered basis v = (none, ⟨v.size, 0, 0⟩) := by
  simp only [normalizeMetered, h]

#print axioms normalizeMetered_spec
#print axioms normalizeMetered_refusal

end AspisE2E.F2Night
