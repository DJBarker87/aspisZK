import AspisRR148Bounds

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round149
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable

/-- A graph target cannot inspect its designated coordinate, even indirectly
through earlier control flow. This is a universal code equality, not a law. -/
def Erased {J A : Type} [DecidableEq J] (j : J) (target : (J → A) → A) : Prop :=
  ∀ u a, target (Function.update u j a) = target u

theorem graph_mass {J A : Type} [Fintype J] [DecidableEq J]
    [Fintype A] [Nonempty A] [DecidableEq A]
    (j : J) (target : (J → A) → A) (erased : Erased j target) :
    mean (fun u => if u j = target u then (1:ℚ) else 0) = 1 / Fintype.card A := by
  have erase : ∀ u a, target (Function.update u j a) = target u := erased
  rw [resample_cell j]
  simp only [Function.update_self,erase]
  rw [mean_comm]
  have atom (u : J → A) :
      mean (fun a : A => if a = target u then (1:ℚ) else 0) = 1 / Fintype.card A := by
    simp [mean]
  simp only [atom,mean_const]

theorem mean_mono {X : Type} [Fintype X] (f g : X → ℚ)
    (h : ∀ x, f x ≤ g x) : mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

theorem mean_sum {X T : Type} [Fintype X] [Fintype T] (f : T → X → ℚ) :
    mean (fun x => ∑ t, f t x) = ∑ t, mean (f t) := by
  simp only [mean,Finset.sum_div]
  rw [Finset.sum_comm]

/-- Exact finite union accounting; the index set is the supplied incidence
list, including repeats. No quadratic relaxation occurs. -/
theorem cover_mass {X T : Type} [Fintype X] [Fintype T]
    (E : X → Prop) (cell : T → X → Prop)
    (cover : ∀ x, E x → ∃ t, cell t x) :
    mean (fun x => if E x then (1:ℚ) else 0) ≤
      ∑ t, mean (fun x => if cell t x then (1:ℚ) else 0) := by
  rw [← mean_sum]
  apply mean_mono
  intro x
  have nn (t : T) : (0:ℚ) ≤ if cell t x then 1 else 0 := by split_ifs <;> norm_num
  by_cases he : E x
  · obtain ⟨t,ht⟩ := cover x he
    simpa only [he,ht,ite_true] using
      (Finset.single_le_sum (fun t _ => nn t) (Finset.mem_univ t))
  · simpa only [he,ite_false] using Finset.sum_nonneg (fun t _ => nn t)

#print axioms graph_mass
#print axioms cover_mass
end AspisRR.Round149
