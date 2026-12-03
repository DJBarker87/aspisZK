import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Pure Mathlib core for single-coordinate uniform hit bound on a finite
function space `I → S`. Developed on the Mac before host compilation. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical

namespace ManySpend.RplHidden.Core

def avg {X : Type*} [Fintype X] (f : X → ℚ) : ℚ :=
  (∑ x : X, f x) / (Fintype.card X : ℚ)

def ind (P : Prop) : ℚ := if P then 1 else 0

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by
  unfold ind; split_ifs <;> norm_num

theorem card_pos_rat {X : Type*} [Fintype X] [Nonempty X] : (0 : ℚ) < (Fintype.card X : ℚ) := by
  exact_mod_cast Fintype.card_pos (α := X)

theorem avg_le {X : Type*} [Fintype X] {f g : X → ℚ} (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem avg_mul_const {X : Type*} [Fintype X] (f : X → ℚ) (c : ℚ) :
    avg (fun x => f x * c) = avg f * c := by
  unfold avg
  rw [← Finset.sum_mul, div_mul_eq_mul_div]

/-- Counting bound: for an injective map `g : S → B` and a list `l : List B`,
the uniform average over `v : S` of `ind (g v ∈ l)` is at most `l.length / |S|`. -/
theorem avg_mem_list_le {S B : Type*} [Fintype S] [Nonempty S]
    (g : S → B) (hg : Function.Injective g) (l : List B) :
    avg (fun v : S => ind (g v ∈ l)) ≤ (l.length : ℚ) / (Fintype.card S : ℚ) := by
  unfold avg ind
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  dsimp only
  have hsum : (∑ v : S, if g v ∈ l then (1 : ℚ) else 0) =
      ((Finset.univ.filter (fun v : S => g v ∈ l)).card : ℚ) := by
    rw [← Finset.sum_filter (p := fun v : S => g v ∈ l) (f := fun _ => (1 : ℚ))]
    simp
  have hcongr : (∑ v : S, @ite ℚ (g v ∈ l) (Classical.propDecidable _) 1 0) =
      (∑ v : S, if g v ∈ l then (1 : ℚ) else 0) :=
    Finset.sum_congr rfl (fun v _ => by by_cases h : g v ∈ l <;> simp [h])
  rw [hcongr, hsum]
  have hcard : (Finset.univ.filter (fun v : S => g v ∈ l)).card ≤ l.length := by
    have hinj : (Finset.univ.filter (fun v : S => g v ∈ l)).card =
        ((Finset.univ.filter (fun v : S => g v ∈ l)).image g).card :=
      (Finset.card_image_of_injective _ hg).symm
    rw [hinj]
    have hsub : (Finset.univ.filter (fun v : S => g v ∈ l)).image g ⊆ l.toFinset := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
    exact (Finset.card_le_card hsub).trans (List.toFinset_card_le l)
  exact_mod_cast hcard

/-- Resampling one coordinate `c : I` preserves the uniform average over `I → S`. -/
theorem avg_update_coord {I S : Type*} [Fintype I] [Fintype S] [Nonempty S]
    (c : I) (f : (I → S) → ℚ) :
    avg f = avg (fun r : I → S => avg (fun v : S => f (Function.update r c v))) := by
  let φ : (I → S) × S → (I → S) × S := fun p => (Function.update p.1 c p.2, p.1 c)
  have hφ : Function.Involutive φ := by
    intro ⟨r, v⟩
    ext x
    · simp only [φ, Function.update_idem, Function.update_eq_self]
    · simp only [φ, Function.update_self]
  have hsum : ∑ r : I → S, ∑ v : S, f (Function.update r c v) =
      (Fintype.card S : ℚ) * ∑ r : I → S, f r := by
    have h1 : ∑ r : I → S, ∑ v : S, f (Function.update r c v) =
        ∑ p : (I → S) × S, f (φ p).1 := by
      rw [Fintype.sum_prod_type]
    rw [h1]
    have h2 : ∑ p : (I → S) × S, f (φ p).1 = ∑ p : (I → S) × S, f p.1 :=
      Equiv.sum_comp (hφ.toPerm φ) (fun p => f p.1)
    rw [h2, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hS : (Fintype.card S : ℚ) ≠ 0 := ne_of_gt (card_pos_rat (X := S))
  unfold avg
  rw [← Finset.sum_div, hsum, mul_div_cancel_left₀ _ hS]

/-- If `P` and `l` do not depend on coordinate `c`, `g` is injective in `v`,
and `(l r).length ≤ L`, then the average of `ind (P r ∧ g r (r c) ∈ l r)` is
at most `(L / |S|) * avg (fun r => ind (P r))`. -/
theorem avg_coord_hit_le {I S B : Type*} [Fintype I] [Fintype S] [Nonempty S]
    (c : I) (P : (I → S) → Prop) (g : (I → S) → S → B) (l : (I → S) → List B) (L : Nat)
    (hP : ∀ r v, P (Function.update r c v) ↔ P r)
    (hg_indep : ∀ r v x, g (Function.update r c v) x = g r x)
    (hg_inj : ∀ r, Function.Injective (g r))
    (hl_indep : ∀ r v, l (Function.update r c v) = l r)
    (hl_len : ∀ r, (l r).length ≤ L) :
    avg (fun r : I → S => ind (P r ∧ g r (r c) ∈ l r)) ≤
      avg (fun r : I → S => ind (P r)) * ((L : ℚ) / (Fintype.card S : ℚ)) := by
  rw [avg_update_coord c, ← avg_mul_const]
  apply avg_le
  intro r
  have hrew : (fun v : S => ind (P (Function.update r c v) ∧
        g (Function.update r c v) (Function.update r c v c) ∈ l (Function.update r c v))) =
      (fun v : S => ind (P r ∧ g r v ∈ l r)) := by
    funext v
    simp only [Function.update_self, hg_indep, hl_indep]
    exact congrArg ind (propext (and_congr_left (fun _ => hP r v)))
  rw [hrew]
  by_cases hpr : P r
  · have hpr' : ind (P r) = 1 := by simp [ind, hpr]
    rw [hpr', one_mul]
    have hrew2 : (fun v : S => ind (P r ∧ g r v ∈ l r)) = (fun v : S => ind (g r v ∈ l r)) := by
      funext v; simp [hpr]
    rw [hrew2]
    have h1 := avg_mem_list_le (g r) (hg_inj r) (l r)
    have h2 : ((l r).length : ℚ) / (Fintype.card S : ℚ) ≤ (L : ℚ) / (Fintype.card S : ℚ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hl_len r) (Nat.cast_nonneg _)
    exact h1.trans h2
  · have hpr' : ind (P r) = 0 := by simp [ind, hpr]
    rw [hpr', zero_mul]
    unfold avg ind
    simp [hpr]

/-- Complementary lower bound: `avg (ind (P r ∧ g r (r c) ∉ l r)) ≥ (1 - L/|S|) * avg (ind (P r))`. -/
theorem avg_coord_miss_ge {I S B : Type*} [Fintype I] [Fintype S] [Nonempty S]
    (c : I) (P : (I → S) → Prop) (g : (I → S) → S → B) (l : (I → S) → List B) (L : Nat)
    (hP : ∀ r v, P (Function.update r c v) ↔ P r)
    (hg_indep : ∀ r v x, g (Function.update r c v) x = g r x)
    (hg_inj : ∀ r, Function.Injective (g r))
    (hl_indep : ∀ r v, l (Function.update r c v) = l r)
    (hl_len : ∀ r, (l r).length ≤ L) :
    avg (fun r : I → S => ind (P r)) * (1 - (L : ℚ) / (Fintype.card S : ℚ)) ≤
      avg (fun r : I → S => ind (P r ∧ g r (r c) ∉ l r)) := by
  have hsplit : avg (fun r : I → S => ind (P r)) =
      avg (fun r : I → S => ind (P r ∧ g r (r c) ∉ l r)) +
      avg (fun r : I → S => ind (P r ∧ g r (r c) ∈ l r)) := by
    unfold avg
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    unfold ind
    by_cases h1 : P r <;> by_cases h2 : g r (r c) ∈ l r <;> simp [h1, h2]
  have hhit := avg_coord_hit_le c P g l L hP hg_indep hg_inj hl_indep hl_len
  linarith

end ManySpend.RplHidden.Core

#print axioms ManySpend.RplHidden.Core.avg_mem_list_le
#print axioms ManySpend.RplHidden.Core.avg_coord_hit_le
#print axioms ManySpend.RplHidden.Core.avg_coord_miss_ge
