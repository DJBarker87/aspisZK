import ZK.Model
import Mathlib.Algebra.Polynomial.Roots

noncomputable section
namespace V2.ZK
open PMF Polynomial
open scoped Classical

variable {F : Type} [Field F]

/-- Pad the distinct roots to a list of d guesses. -/
theorem guesses (D : Polynomial F) {d : ℕ} (h : D.natDegree ≤ d) :
    ∃ g : Fin d → F, ∀ z ∈ D.roots, ∃ i, g i = z := by
  let s := D.roots.toFinset
  have size : Fintype.card s ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' D).trans h)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  refine ⟨Function.extend e Subtype.val (fun _ => (0 : F)), ?_⟩
  intro z hz
  let y : s := ⟨z, Multiset.mem_toFinset.mpr hz⟩
  exact ⟨e y, e.injective.extend_apply _ _ y⟩

variable {A E : Type} [Fintype A] (p : PMF A) (other : A → E) (eta : A → F)
  (basisFail : A → Prop) {a : ℝ}

/-- A guess may depend on all blocks except η. For a fixed base completion
    the polynomial can also depend on those blocks. -/
theorem exceptional (basis : avg p (fun w => if basisFail w then 1 else 0) ≤ 2*a)
    (fresh : ∀ g : E → F, avg p (fun w => if g (other w) = eta w then 1 else 0) ≤ a)
    (D : E → Polynomial F) (degree : ∀ e, (D e).natDegree ≤ 270)
    (cost : A → ℝ) (unit : ∀ w, cost w ≤ 1)
    (cause : ∀ w, 0 < cost w → ¬basisFail w → D (other w) ≠ 0 ∧
      (D (other w)).eval (eta w) = 0) :
    avg p cost ≤ 272*a := by
  choose g hg using fun e => guesses (D e) (degree e)
  let hit := fun i w => if g (other w) i = eta w then (1 : ℝ) else 0
  have nn (i w) : 0 ≤ hit i w := by unfold hit; split <;> simp
  have bound (w : A) :
      cost w ≤ (if basisFail w then 1 else 0) + ∑ i, hit i w := by
    by_cases b : basisFail w
    · rw [if_pos b]
      exact (unit w).trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => nn i w)))
    rw [if_neg b, zero_add]
    by_cases c : 0 < cost w
    · obtain ⟨ne, root⟩ := cause w c b
      obtain ⟨i, hi⟩ := hg (other w) (eta w) ((mem_roots ne).mpr root)
      apply (unit w).trans
      have le := Finset.single_le_sum (f := fun j => hit j w) (fun j _ => nn j w)
        (Finset.mem_univ i)
      rwa [show hit i w = 1 from if_pos hi] at le
    exact (le_of_not_gt c).trans (Finset.sum_nonneg (fun i _ => nn i w))
  calc
    avg p cost ≤ avg p (fun w => (if basisFail w then 1 else 0) + ∑ i, hit i w) :=
      Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (bound w) ENNReal.toReal_nonneg)
    _ = avg p (fun w => if basisFail w then 1 else 0) + ∑ i, avg p (hit i) := by
      simp only [avg, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      rw [Finset.sum_comm]
    _ ≤ 2*a + ∑ _ : Fin 270, a :=
      add_le_add basis (Finset.sum_le_sum (fun i _ => fresh (fun e => g e i)))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

variable {M R T : Type} [Field M] [Fintype M]
  (pub : T → Public M F) (priv : ∀ t, Private (pub t)) (guard : A → R ⊕ Option T)

/-- Average over completions only after bounding the exceptional η values
    separately at each completion. Rejections and scan errors cost zero. -/
theorem publication_bound
    (basis : avg p (fun w => if basisFail w then 1 else 0) ≤ 2*a)
    (fresh : ∀ g : E → F, avg p (fun w => if g (other w) = eta w then 1 else 0) ≤ a)
    (D : V M 8250 → E → Polynomial F)
    (degree : ∀ x e, (D x e).natDegree ≤ 270)
    (cause : ∀ x w t, guard w = .inr (some t) → ¬basisFail w →
      ¬Good (pub t) (priv t) x → D x (other w) ≠ 0 ∧ (D x (other w)).eval (eta w) = 0) :
    avg p (publicationLoss pub priv guard) ≤ 272*a := by
  let q := uniformOfFintype (V M 8250)
  let fee := fun x w => match guard w with
    | .inr (some t) => if Good (pub t) (priv t) x then (0 : ℝ) else 1
    | _ => 0
  have eq (w) : publicationLoss pub priv guard w = avg q (fun x => fee x w) := by
    unfold publicationLoss
    cases h : guard w with
    | inl => simp [avg, fee, h]
    | inr t => cases t <;> simp [avg, fee, h, loss, q]
  have one (x) : avg p (fee x) ≤ 272*a := by
    apply exceptional p other eta basisFail basis fresh (D x) (degree x)
    · intro w
      unfold fee
      split
      · split <;> simp
      · simp
    · intro w c b
      unfold fee at c
      split at c
      · rename_i t ht
        exact cause x w t ht b (by intro ok; simp [ok] at c)
      · exact False.elim (lt_irrefl _ c)
  calc
    avg p (publicationLoss pub priv guard) = avg q (fun x => avg p (fee x)) := by
      simp only [avg, eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun w _ =>
        mul_left_comm _ _ _))
    _ ≤ ∑ x, (q x).toReal * (272*a) :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (one x) ENNReal.toReal_nonneg)
    _ = _ := by rw [← Finset.sum_mul, mass, one_mul]

#print axioms guesses
#print axioms exceptional
#print axioms publication_bound
end V2.ZK
