import RplHiddenCoordCore

/-! Pure Mathlib core for JOB gm-hidden2:
(1) `fiber_expectation_transfer`: transferring an expectation across a family of
    expectation-preserving maps `Φ t` that each preserve the fiber `τ z.1 = t`.
(2) `avg_pair_eq`: on a uniform finite function space `I → S`, two distinct
    coordinates collide with exact probability `1 / |S|`.
(3) `ind_exists_fin_le` and `ind_or_le`: elementary indicator union bounds. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical

namespace ManySpend.RplHiddenW.Core
open ManySpend.RplHidden.Core

theorem ind_or_le (P Q : Prop) : ind (P ∨ Q) ≤ ind P + ind Q := by
  unfold ind
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  unfold ind
  by_cases hP : P
  · simp [hP, h hP]
  · by_cases hQ : Q <;> simp [hP, hQ]

theorem ind_exists_fin_le {m : Nat} (P : Fin m → Prop) :
    ind (∃ k : Fin m, P k) ≤ ∑ k : Fin m, ind (P k) := by
  by_cases h : ∃ k : Fin m, P k
  · obtain ⟨k, hk⟩ := h
    have h1 : ind (∃ k : Fin m, P k) = 1 := by unfold ind; rw [if_pos ⟨k, hk⟩]
    rw [h1]
    have hle : ind (P k) ≤ ∑ j : Fin m, ind (P j) :=
      Finset.single_le_sum (fun j _ => ind_nonneg (P j)) (Finset.mem_univ k)
    have hk1 : ind (P k) = 1 := by unfold ind; rw [if_pos hk]
    linarith
  · have h0 : ind (∃ k : Fin m, P k) = 0 := by unfold ind; rw [if_neg h]
    rw [h0]
    exact Finset.sum_nonneg (fun j _ => ind_nonneg (P j))

theorem ind_exists_list_le {α : Type*} (L : List α) (P : α → Prop) :
    ind (∃ x ∈ L, P x) ≤ (L.map (fun x => ind (P x))).sum := by
  induction L with
  | nil =>
    have : ¬ (∃ x ∈ ([] : List α), P x) := by simp
    unfold ind; rw [if_neg this]; simp
  | cons a rest ih =>
    have hsub : (∃ x ∈ a :: rest, P x) ↔ (P a ∨ ∃ x ∈ rest, P x) := by
      simp
    have h1 : ind (∃ x ∈ a :: rest, P x) = ind (P a ∨ ∃ x ∈ rest, P x) :=
      congrArg ind (propext hsub)
    rw [h1, List.map_cons, List.sum_cons]
    linarith [ind_or_le (P a) (∃ x ∈ rest, P x), ih]

/-- Fiber-partition expectation transfer: if `Φ t` preserves `E` for every `t` and
preserves membership in the fiber `τ z.1 = t`, then `E g = E (fun z => g (Φ (τ z.1) z))`. -/
theorem fiber_expectation_transfer {A B T : Type*} [Fintype A]
    (E : (A × B → ℚ) → ℚ)
    (E_sum : ∀ (S : Finset T) (f : T → A × B → ℚ),
      E (fun z => ∑ t ∈ S, f t z) = ∑ t ∈ S, E (f t))
    (E_congr : ∀ f g, (∀ z, f z = g z) → E f = E g)
    (τ : A → T)
    (Φ : T → A × B → A × B)
    (hpres : ∀ t f, E (fun z => f (Φ t z)) = E f)
    (hfiber : ∀ t z, τ (Φ t z).1 = t ↔ τ z.1 = t)
    (g : A × B → ℚ) :
    E g = E (fun z => g (Φ (τ z.1) z)) := by
  let S : Finset T := Finset.univ.image τ
  have hmem : ∀ z : A × B, τ z.1 ∈ S := fun z => Finset.mem_image_of_mem τ (Finset.mem_univ z.1)
  have h1 : E g = E (fun z => ∑ t ∈ S, if τ z.1 = t then g z else 0) :=
    E_congr _ _ (fun z => by rw [Finset.sum_ite_eq S (τ z.1) (fun _ => g z), if_pos (hmem z)])
  rw [h1, E_sum]
  have h2 : ∑ t ∈ S, E (fun z => if τ z.1 = t then g z else 0) =
      ∑ t ∈ S, E (fun z => if τ z.1 = t then g (Φ t z) else 0) := by
    apply Finset.sum_congr rfl
    intro t _
    rw [← hpres t (fun z => if τ z.1 = t then g z else 0)]
    exact E_congr _ _ (fun z => by simp only [hfiber t z])
  rw [h2, ← E_sum]
  exact E_congr _ _ (fun z => by
    rw [Finset.sum_ite_eq S (τ z.1) (fun t => g (Φ t z)), if_pos (hmem z)])

/-- Two distinct coordinates of a uniform random function `f : I → S` collide
with probability at most `1 / |S|`. -/
theorem avg_pair_eq_le {I S : Type*} [Fintype I] [Fintype S] [Nonempty S]
    (i j : I) (hne : i ≠ j) :
    avg (fun f : I → S => ind (f i = f j)) ≤ 1 / (Fintype.card S : ℚ) := by
  have h := avg_coord_hit_le (I := I) (S := S) (B := S) i (fun _ => True)
    (fun _ x => x) (fun f => [f j]) 1
    (fun _ _ => Iff.rfl)
    (fun _ _ _ => rfl)
    (fun _ => Function.injective_id)
    (fun f v => by simp [Function.update_of_ne hne.symm])
    (fun _ => le_rfl)
  have h1 : avg (fun _ : I → S => ind True) = 1 := by
    haveI : Nonempty (I → S) := ⟨fun _ => Classical.arbitrary S⟩
    have hcard : (Fintype.card (I → S) : ℚ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero (α := I → S)
    unfold avg ind
    simp [hcard]
  have h2 : (fun f : I → S => ind (True ∧ f i ∈ [f j])) = (fun f : I → S => ind (f i = f j)) := by
    funext f; simp [ind]
  rw [h2, h1, one_mul] at h
  simpa using h

end ManySpend.RplHiddenW.Core
end

#print axioms ManySpend.RplHiddenW.Core.fiber_expectation_transfer
#print axioms ManySpend.RplHiddenW.Core.avg_pair_eq_le
