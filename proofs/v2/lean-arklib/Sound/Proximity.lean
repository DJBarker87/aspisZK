import Sound.Query

open Polynomial Finset
open scoped Classical
noncomputable section
namespace V2.Sound

variable {Ω K P : Type} [Fintype Ω] [Nonempty Ω] [Fintype P]

/-- S may depend on the whole history before the query scan. No restriction
on the distribution of incomplete scans is required. -/
theorem scan {I : Type} [DecidableEq I] (past : Ω → P) (S : P → Finset I) (q : Ω → Finset I)
    (law : ∀ i (t : Finset I), t.card = 21 →
      prob {w | past w = i ∧ q w = t} ≤ prob {w | past w = i} / (Nat.choose N 21 : ℚ))
    (E : Finset Ω) (hit : ∀ w ∈ E,
      (S (past w)).card ≤ 25487 ∧ q w ⊆ S (past w) ∧ (q w).card = 21) :
    prob E ≤ H := by
  let mass := fun i => prob {w | past w = i}
  have total : ∑ i, mass i = 1 := by
    unfold mass prob
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter univ univ past]
    simp [Fintype.card_ne_zero]
  let D := fun i => E.filter (fun w => past w = i)
  have localBound (i : P) : prob (D i) ≤ mass i * H := by
    have hm : 0 ≤ mass i := by unfold mass prob; positivity
    have hN : (0:ℚ) ≤ Nat.choose N 21 := Nat.cast_nonneg _
    by_cases h : (S i).card ≤ 25487
    · have size : ((S i).powersetCard 21).card ≤ Nat.choose 25487 21 := by
        rw [card_powersetCard]
        exact Nat.choose_le_choose 21 h
      unfold H
      rw [← mul_div_assoc, mul_comm (mass i), mul_div_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (div_nonneg hm hN))
      apply charge _ (fun t => {w | past w = i ∧ q w = t}) _
        (fun t ht => law i t (mem_powersetCard.mp ht).2)
      intro w hw
      obtain ⟨hE,rfl⟩ := mem_filter.mp hw
      exact ⟨q w, mem_powersetCard.mpr (hit w hE).2, mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩
    · have he : D i = ∅ := by
        apply eq_empty_of_forall_notMem
        intro w hw
        obtain ⟨hE,rfl⟩ := mem_filter.mp hw
        exact h (hit w hE).1
      rw [he, show prob (∅ : Finset Ω) = 0 by simp [prob]]
      exact mul_nonneg hm (div_nonneg (Nat.cast_nonneg _) hN)
  apply le_trans (cover univ D (fun i => mass i * H)
    (fun w hw => ⟨_, mem_univ _, mem_filter.mpr ⟨hw,rfl⟩⟩) (fun i _ => localBound i))
  rw [← sum_mul, total, one_mul]

variable [Field K] [Fintype K]

/-- The common support is large enough for a joint ambient interpolant. -/
def joint (x : Circle → K) (S : Finset Line₁) (W : Circle → K)
    (U : Fin 29 → Circle → K) : Prop :=
  let A := S ×ˢ (univ : Finset (Fin 4))
  101951 ≤ A.card ∧ fits x 1024 A W ∧ ∀ j, fits x 1024 A (U j)

/-- If all sampled positions satisfy both tests, failure of joint ambient
interpolation costs at most one scan charge and the three lifting charges.
Each fibre reconstruction is an explicit algebraic hypothesis. -/
theorem proximity (bch25_theorem_4_6 : BCH25_Theorem_4_6 K)
    (order : Nat.card K = (2^31-1)^10)
    (x₀ : Circle → K) (x₁ : Line₁ → K) (x₂ : Line₂ → K)
    (i₀ : Function.Injective x₀) (i₁ : Function.Injective x₁) (i₂ : Function.Injective x₂)
    {b : ℚ} (hb : 0 ≤ b) (past : Fin 29 → Ω → P) (s t r : Ω → P)
    (g : Fin 29 → Ω → K) (α β : Ω → K)
    (h : ∀ j, Fresh (past j) (g j) b) (h₁ : Fresh s α b) (h₂ : Fresh t β b)
    (line : Fin 29 → P → Fin 2 → Circle → K)
    (u : P → Fin 4 → Line₁ → K) (v : P → Fin 4 → Line₂ → K)
    (W : Ω → Circle → K) (U : Ω → Fin 29 → Circle → K)
    (batch : Ω → Circle → K) (V : Ω → Line₁ → K) (f : Ω → K[X])
    (S : P → Finset Line₁) (q : Ω → Finset Line₁)
    (law : ∀ i (a : Finset Line₁), a.card = 21 →
      prob {w | r w = i ∧ q w = a} ≤ prob {w | r w = i} / (Nat.choose N 21 : ℚ))
    (eq : ∀ w i, batch w i = W w i + ∑ j, g j w * U w j i)
    (dir : ∀ w j, line j (past j w) 1 = U w j)
    (at_g : ∀ w j, mix (line j (past j w)) (g j w) = batch w)
    (reassemble : ∀ w A, (∀ j, fits x₂ 63 A (v (t w) j)) → fits x₁ 255 (A ×ˢ univ) (V w))
    (circle : ∀ w A, (∀ j, fits x₁ 255 A (u (s w) j)) → fits x₀ 1024 (A ×ˢ univ) (batch w))
    (E : Finset Ω) (sampled : ∀ w ∈ E, q w ⊆ S (r w) ∧ (q w).card = 21)
    (hf : ∀ w ∈ E, (f w).natDegree ≤ 63)
    (test₁ : ∀ w ∈ E, ∀ i ∈ S (r w), mix (u (s w)) (α w) i = V w i)
    (test₂ : ∀ w ∈ E, ∀ i ∈ S (r w), mix (v (t w)) (β w) i.1 = (f w).eval (x₂ i.1))
    (failure : ∀ w ∈ E, ¬ joint x₀ (S (r w)) (W w) (U w)) :
    prob E ≤ H + (29 * (k0 * b) + (k1 * b + k2 * b)) := by
  have len : Fintype.card Circle = 8388608 := by
    simp only [Circle, Line₁, Line₂, Fintype.card_prod, Fintype.card_fin]
  have len₁ : Fintype.card Line₁ = 2097152 := by
    simp only [Line₁, Line₂, Fintype.card_prod, Fintype.card_fin]
  have ca := lift_cost bch25_theorem_4_6 order len len₁ (Fintype.card_fin 524288)
    x₀ x₁ x₂ i₀ i₁ i₂ hb past s t g α β h h₁ h₂ line u v
  have draws := scan r S q law (E.filter fun w => (S (r w)).card ≤ 25487)
    (fun w hw => ⟨(mem_filter.mp hw).2, sampled w (mem_filter.mp hw).1⟩)
  refine (prob_mono ?_).trans (prob_join draws ca)
  intro w hw
  by_cases hs : (S (r w)).card ≤ 25487
  · exact mem_union_left _ (mem_filter.mpr ⟨hw,hs⟩)
  apply mem_union_right
  by_contra hbad
  have good₁ : lifts x₁ 255 25488 (u (s w)) (α w) := by
    by_contra he
    exact hbad (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he⟩)))
  have good₂ : lifts x₂ 63 6372 (v (t w)) (β w) := by
    by_contra he
    exact hbad (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he⟩)))
  have good : ∀ j, lifts x₀ 1024 101951 (line j (past j w)) (g j w) := by
    intro j
    by_contra he
    exact hbad (mem_union_left _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,he⟩⟩))
  obtain ⟨size, fit⟩ := backwards x₁ x₂ _ _ _ _ _ _ (hf w hw) (S (r w)) (by omega)
    (test₁ w hw) (test₂ w hw) good₁ good₂ (reassemble w) x₀ _ (circle w _)
  exact failure w hw ⟨size, affine x₀ _ size (W w) (U w) (fun j => g j w) _ (eq w)
    (fun j => line j (past j w)) (dir w) (at_g w) good fit⟩

#print axioms proximity
#print axioms scan
end V2.Sound
