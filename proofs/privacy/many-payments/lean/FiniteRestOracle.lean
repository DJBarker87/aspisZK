import FiniteOracleSplit

/-! One oracle carrier for all rest-dependent candidate unions. Rest may have
function-valued components; only the finite support of its Law is used. -/
noncomputable section
open Classical
open scoped BigOperators
set_option autoImplicit false
namespace ManySpend.FiniteLaw
open HonestCall PTOP.PrivacyGame PTOP.PrivacyGame.Chain ManySpend.FiniteTree
variable {R Q A : Type}

def support (L : Law R) : Finset R := (L.weights.map Prod.fst).toFinset

def carrier (L : Law R) (U : R → Finset Q) : Finset Q := (support L).biUnion U

theorem subset_carrier (L : Law R) (U : R → Finset Q) (r : R)
    (hr : r ∈ support L) : U r ⊆ carrier L U := by
  intro q hq
  exact Finset.mem_biUnion.mpr ⟨r,hr,hq⟩

theorem expectation_congr_support (L : Law R) (f g : R → ℚ)
    (h : ∀ r ∈ support L, f r = g r) : expectation L f = expectation L g := by
  unfold expectation listExpect
  congr 1
  apply List.map_congr_left
  intro z hz
  rw [h z.1 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩))]

/-- Moving independent finite rest outside the table average is exact. -/
theorem expectation_average [Fintype A] (L : Law R) (f : R → A → ℚ) :
    expectation L (fun r => average (f r)) = average (fun a => expectation L (fun r => f r a)) := by
  have core : ∀ xs : List (R × ℚ),
      listExpect xs (fun r => average (f r)) = average (fun a => listExpect xs (fun r => f r a)) := by
    intro xs
    induction xs with
    | nil => simp only [listExpect,List.map_nil,List.sum_nil,average,Finset.sum_const_zero,zero_div]
    | cons z xs ih =>
      simp only [listExpect,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
      simp only [average,Finset.sum_add_distrib,← Finset.mul_sum,add_div,mul_div_assoc]
  exact core L.weights

/-- The candidate union can vary with independent rest. No conditioning on
selected statements is involved and the complement stays in the observation. -/
theorem expectation_split [Fintype A] (L : Law R) (U : R → Finset Q)
    (D : Finset Q) (cover : ∀ r ∈ support L, U r ⊆ D)
    (fixed : Q → A) (test : R → (Q → A) → ℚ) :
    average (fun table : ↥D → A => expectation L (fun r => test r (extendTable D fixed table))) =
      expectation L (fun r => average (fun outside : Outside D (U r) → A =>
        average (fun inside : ↥(U r) → A =>
          test r (extendTable (U r) (outsideTable D (U r) fixed outside) inside)))) := by
  rw [← expectation_average]
  apply expectation_congr_support
  intro r hr
  exact average_extend_split D (U r) (cover r hr) fixed (test r)

/-- The coverage premise above is discharged by a finite union of Law support.
This constructs the common carrier before drawing any oracle answers. -/
theorem expectation_carrier_split [Fintype A] (L : Law R) (U : R → Finset Q)
    (fixed : Q → A) (test : R → (Q → A) → ℚ) :
    average (fun table : ↥(carrier L U) → A =>
      expectation L (fun r => test r (extendTable (carrier L U) fixed table))) =
    expectation L (fun r => average (fun outside : Outside (carrier L U) (U r) → A =>
      average (fun inside : ↥(U r) → A =>
        test r (extendTable (U r) (outsideTable (carrier L U) (U r) fixed outside) inside)))) :=
  expectation_split L U (carrier L U) (subset_carrier L U) fixed test

end ManySpend.FiniteLaw
end
#print axioms ManySpend.FiniteLaw.expectation_average
#print axioms ManySpend.FiniteLaw.expectation_carrier_split
