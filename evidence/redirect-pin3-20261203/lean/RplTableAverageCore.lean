import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Prod

/-! Relate one uniform table on a sum domain to independent uniform tables. -/
noncomputable section
namespace ManySpend.RplTable
open scoped BigOperators
open Classical
set_option autoImplicit false

def mean {X : Type} [Fintype X] (f : X → ℚ) : ℚ := (∑ x, f x) / Fintype.card X

theorem mean_equiv {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (f : Y → ℚ) :
    mean (fun x => f (e x)) = mean f := by
  unfold mean
  rw [Fintype.card_congr e, e.sum_comp]

theorem mean_prod {X Y : Type} [Fintype X] [Fintype Y] (f : X × Y → ℚ) :
    mean f = mean (fun x => mean (fun y => f (x,y))) := by
  simp only [mean, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div]
  rw [mul_comm]
  congr 1
  exact Fintype.sum_prod_type f

theorem mean_comm {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ℚ) :
    mean (fun x => mean (f x)) = mean (fun y => mean (fun x => f x y)) := by
  simp only [mean, ← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm]

/-- Move a front pair behind two unchanged finite coordinates. -/
theorem front_pair {H R J F : Type} [Fintype H] [Fintype R] [Fintype J] [Fintype F]
    (f : H → R → J → F → ℚ) :
    mean (fun h => mean (fun r => mean (fun j => mean (f h r j)))) =
      mean (fun j => mean (fun a => mean (fun h => mean (fun r => f h r j a)))) := by
  calc
    _ = mean (fun h => mean (fun j => mean (fun a => mean (fun r => f h r j a)))) := by
      apply congrArg mean
      funext h
      rw [mean_comm]
      apply congrArg mean
      funext j
      exact mean_comm _
    _ = _ := by
      rw [mean_comm]
      apply congrArg mean
      funext j
      exact mean_comm _

theorem split_mean {Q C A : Type} [Fintype Q] [Fintype C] [Fintype A]
    (f : (Q → A) → (C → A) → ℚ) :
    mean (fun t : Q ⊕ C → A => f (fun q => t (.inl q)) (fun c => t (.inr c))) =
      mean (fun H => mean (fun tr => f H tr)) :=
  (mean_equiv (Equiv.sumArrowEquivProdArrow Q C A) (fun z => f z.1 z.2)).trans
    (mean_prod (fun z : (Q → A) × (C → A) => f z.1 z.2))

theorem pack_split {Q C A : Type} (t : Q ⊕ C → A) :
    Sum.elim (fun q => t (.inl q)) (fun c => t (.inr c)) = t := by
  funext s
  cases s <;> rfl

/-- Mass preservation on the joined table transports to the product law,
retaining an arbitrary joint test on oracle and seed. -/
theorem product_move {Q C A : Type} [Fintype Q] [Fintype C] [Fintype A]
    (move : (Q ⊕ C → A) → (Q ⊕ C → A))
    (mass : ∀ test, mean (fun t => test (move t)) = mean test)
    (test : (Q → A) → (C → A) → ℚ) :
    mean (fun H => mean (fun tr =>
      let t := move (Sum.elim H tr)
      test (fun q => t (.inl q)) (fun c => t (.inr c)))) =
    mean (fun H => mean (fun tr => test H tr)) := by
  rw [← split_mean]
  simp only [pack_split]
  exact (mass (fun t => test (fun q => t (.inl q)) (fun c => t (.inr c)))).trans
    (split_mean test)
end ManySpend.RplTable
end
#print axioms ManySpend.RplTable.split_mean
#print axioms ManySpend.RplTable.product_move

#print axioms ManySpend.RplTable.front_pair
