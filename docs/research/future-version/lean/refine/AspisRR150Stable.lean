import AspisRR150Guessing

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round150.StableSelection
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
variable {J : Type} [Fintype J] [DecidableEq J] {A : J → Type}

/-- Coordinate alphabets may differ (in particular, coins and tape answers).
Baseline and other rest data can be included as never-selected coordinates. -/
def Stable (select : ((j : J) → A j) → Finset J) : Prop :=
  ∀ u j, j ∈ select u → ∀ a, select (Function.update u j a) = select u

def patch (u : (j : J) → A j) (s : Finset J) (v : (j : J) → A j) : (j : J) → A j :=
  fun j => if j ∈ s then v j else u j

theorem patch_stable (select : ((j : J) → A j) → Finset J) (stable : Stable select)
    (u v : (j : J) → A j) (s : Finset J) (sub : s ⊆ select u) :
    select (patch u s v) = select u := by
  induction s using Finset.induction_on with
  | empty =>
    apply congrArg select
    funext j
    simp [patch]
  | @insert j s hj ih =>
    have small : s ⊆ select u := (Finset.subset_insert _ _).trans sub
    have prev := ih small
    have mem : j ∈ select (patch u s v) := by rw [prev]; exact sub (Finset.mem_insert_self _ _)
    have eq : patch u (insert j s) v = Function.update (patch u s v) j (v j) := by
      funext k; by_cases h : k = j
      · subst k; simp [patch]
      · simp [patch,h,Function.update_of_ne h]
    rw [eq,stable _ j mem _,prev]

/-- One-coordinate stability implies full-cylinder stability. No selected
value is allowed to change the selection, even through indirect control. -/
theorem cylinder_stable (select : ((j : J) → A j) → Finset J) (stable : Stable select)
    (u v : (j : J) → A j) (rest : ∀ j, j ∉ select u → v j = u j) :
    select v = select u := by
  have eq : patch u (select u) v = v := by
    funext j; by_cases h : j ∈ select u
    · simp [patch,h]
    · simp [patch,h,rest j h]
  rw [← eq]
  exact patch_stable select stable u v (select u) (Finset.Subset.refl _)

/-- Fix selection and EVERY complementary coordinate. These are the cells;
fixing a path class as well need not give a full product. -/
def Cell (select : ((j : J) → A j) → Finset J) (u v : (j : J) → A j) : Prop :=
  select v = select u ∧ ∀ j, j ∉ select u → v j = u j

theorem cell_iff (select : ((j : J) → A j) → Finset J) (stable : Stable select)
    (u v : (j : J) → A j) : Cell select u v ↔ ∀ j, j ∉ select u → v j = u j :=
  ⟨And.right,fun h => ⟨cylinder_stable select stable u v h,h⟩⟩

theorem cell_equivalence (select : ((j : J) → A j) → Finset J) :
    Equivalence (Cell select) := by
  constructor
  · intro u; exact ⟨rfl,fun _ _ => rfl⟩
  · intro u v h
    refine ⟨h.1.symm,?_⟩
    intro j hj
    exact (h.2 j (by simpa only [h.1] using hj)).symm
  · intro u v w huv hvw
    refine ⟨hvw.1.trans huv.1,?_⟩
    intro j hj
    exact (hvw.2 j (by simpa only [huv.1] using hj)).trans (huv.2 j hj)

/-- Literal full product over precisely the coordinates selected on u.
The inverse is restriction; no global fixed coordinate set is used. -/
def cellEquiv (select : ((j : J) → A j) → Finset J) (stable : Stable select)
    (u : (j : J) → A j) :
    ((j : {j // j ∈ select u}) → A j.val) ≃ {v // Cell select u v} where
  toFun z := ⟨fun j => if h : j ∈ select u then z ⟨j,h⟩ else u j,
    (cell_iff select stable u _).mpr (by intro j hj; simp [hj])⟩
  invFun v j := v.val j.val
  left_inv z := by funext j; simp
  right_inv v := by
    apply Subtype.ext; funext j
    by_cases h : j ∈ select u
    · simp [h]
    · simp [h,v.property.2 j h]

variable [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]

/-- Exact finite-product sampling law WITHIN each cell, for every test.
Thus the selected coordinates are jointly independent and individually
uniform on their own alphabets. No conditional uniformity is postulated. -/
theorem cell_sampling (select : ((j : J) → A j) → Finset J) (stable : Stable select)
    (u : (j : J) → A j) (f : ((j : J) → A j) → ℚ) :
    mean (fun v : {v // Cell select u v} => f v.val) =
      mean (fun z : (j : {j // j ∈ select u}) → A j.val =>
        f ((cellEquiv select stable u) z).val) :=
  (mean_equiv (cellEquiv select stable u) (fun v => f v.val)).symm

theorem cell_card (select : ((j : J) → A j) → Finset J) (stable : Stable select)
    (u : (j : J) → A j) :
    Fintype.card {v // Cell select u v} = ∏ j : {j // j ∈ select u}, Fintype.card (A j.val) := by
  rw [← Fintype.card_congr (cellEquiv select stable u),Fintype.card_pi]

/-- Product-law disintegration, with the actual cell weight. The displayed
identity is on the original uniform full sample, before any path conditioning. -/
theorem cell_weighted_sampling (select : ((j : J) → A j) → Finset J) (stable : Stable select)
    (u : (j : J) → A j) (f : ((j : J) → A j) → ℚ) :
    mean (fun v => if Cell select u v then f v else 0) =
      ((Fintype.card {v // Cell select u v}:ℚ) / Fintype.card ((j : J) → A j)) *
      mean (fun z : (j : {j // j ∈ select u}) → A j.val =>
        f ((cellEquiv select stable u) z).val) := by
  rw [← cell_sampling select stable u f]
  have pos : (Fintype.card {v // Cell select u v}:ℚ) ≠ 0 := by
    have : Nonempty {v // Cell select u v} := ⟨u,(cell_equivalence select).refl u⟩
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card {v // Cell select u v} ≠ 0)
  have sum : (∑ v, if Cell select u v then f v else 0) =
      ∑ v : {v // Cell select u v}, f v.val := by
    simpa only [Finset.sum_filter] using
      (Finset.sum_subtype (Finset.univ.filter (Cell select u)) (by simp) f)
  simp only [mean,sum]
  field_simp

/-- Exact two-tier law: first use a stable selector extension for a class,
then restrict by that class. The indicator stays INSIDE the original product;
the restricted fibre is not asserted independent or uniform. -/
theorem class_restricted_sampling
    (select : ((j : J) → A j) → Finset J) (stable : Stable select)
    (u : (j : J) → A j) (E : ((j : J) → A j) → Prop)
    (f : ((j : J) → A j) → ℚ) :
    mean (fun v => if Cell select u v ∧ E v then f v else 0) =
      ((Fintype.card {v // Cell select u v}:ℚ) / Fintype.card ((j : J) → A j)) *
      mean (fun z : (j : {j // j ∈ select u}) → A j.val =>
        if E ((cellEquiv select stable u) z).val then
          f ((cellEquiv select stable u) z).val else 0) := by
  convert cell_weighted_sampling select stable u (fun v => if E v then f v else 0) using 1
  apply mean_congr; intro v; split_ifs <;> simp_all

/-- Dropping the class restriction bounds its unnormalised contribution.
This is the valid correction to treating a rare class as uniform. -/
theorem class_restricted_le
    (select : ((j : J) → A j) → Finset J) (stable : Stable select)
    (u : (j : J) → A j) (E : ((j : J) → A j) → Prop)
    (f : ((j : J) → A j) → ℚ) (nonneg : ∀ v, 0 ≤ f v) :
    mean (fun v => if Cell select u v ∧ E v then f v else 0) ≤
      ((Fintype.card {v // Cell select u v}:ℚ) / Fintype.card ((j : J) → A j)) *
      mean (fun z : (j : {j // j ∈ select u}) → A j.val =>
        f ((cellEquiv select stable u) z).val) := by
  rw [← cell_weighted_sampling select stable u f]
  apply Round149.mean_mono; intro v
  split_ifs <;> simp_all [nonneg v]

#print axioms patch_stable
#print axioms cylinder_stable
#print axioms cell_iff
#print axioms cell_equivalence
#print axioms cellEquiv
#print axioms cell_sampling
#print axioms cell_card
#print axioms cell_weighted_sampling
#print axioms class_restricted_sampling
#print axioms class_restricted_le
end AspisRR.Round150.StableSelection
