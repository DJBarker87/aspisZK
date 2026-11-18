import AspisRR149Graphs
import AspisGenericGuessingView

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round150
open AspisV8R19.OracleResampling AspisGeneric
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- Only reachable classes count; Class need not itself be finite. -/
def classes {T L : Type} [Fintype T] (g : T → L) : Finset L :=
  Finset.univ.image g

/-- Unnormalised class contributions. There is no assertion that a class
fibre has a product law. The loss is the NUMBER of nonempty fibres. -/
theorem class_sum_bound {T L : Type} [Fintype T]
    (g : T → L) (E : T → Prop) (P : Nat) (d : ℚ) (nonneg : 0 ≤ d)
    (count : (classes g).card ≤ P)
    (cell : ∀ l ∈ classes g,
      mean (fun t => if g t = l ∧ E t then (1:ℚ) else 0) ≤ d) :
    mean (fun t => if E t then (1:ℚ) else 0) ≤ (P:ℚ)*d := by
  calc
    _ ≤ mean (fun t => ∑ l ∈ classes g, if g t = l ∧ E t then (1:ℚ) else 0) := by
      apply Round149.mean_mono; intro t
      have nn : ∀ l : L, 0 ≤ (if g t = l ∧ E t then (1:ℚ) else 0) := by
        intro l; split_ifs <;> norm_num
      by_cases h : E t
      · have mem : g t ∈ classes g := Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩
        simpa only [h,and_true,ite_true] using
          (Finset.single_le_sum (fun l _ => nn l) mem)
      · simp only [h,and_false,ite_false,Finset.sum_const_zero]
        exact le_rfl
    _ = ∑ l ∈ classes g, mean (fun t => if g t = l ∧ E t then (1:ℚ) else 0) := by
      simp only [mean,Finset.sum_div]
      rw [Finset.sum_comm]
    _ ≤ ∑ _l ∈ classes g, d := Finset.sum_le_sum (fun l hl => cell l hl)
    _ = ((classes g).card:ℚ)*d := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count) nonneg

/-- The view is any function of rest and g(rest,block). All previous misses
remain available to the guesser. The block is sampled ONCE under its original
product law. No entropy, posterior-uniformity or conditional law premise. -/
theorem adaptive_guessing_class {A X L : Type}
    [Fintype A] [Nonempty A] [DecidableEq A] [Fintype X]
    (weight : X → ℚ) (positive : ∀ x, 0 ≤ weight x)
    (normalized : ∑ x, weight x = 1) (B W P : Nat)
    (g : X → (Fin B → A) → L)
    (count : ∀ x, (classes (g x)).card ≤ P)
    (choose : X → L → List A → Option A) (range : W < Fintype.card A) :
    (∑ x, weight x * mean (fun v : Fin B → A =>
      if hits (choose x (g x v)) v W = true then (1:ℚ) else 0)) ≤
      (P:ℚ)*((W:ℚ)*B/(Fintype.card A-(W:ℚ))) := by
  have denom : (W:ℚ) < Fintype.card A := by exact_mod_cast range
  have one (x : X) := class_sum_bound (g x)
    (fun v => hits (choose x (g x v)) v W = true) P
    ((W:ℚ)*B/(Fintype.card A-(W:ℚ)))
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sub_nonneg.mpr denom.le)) (count x)
    (by
      intro l _
      calc
        _ ≤ mean (fun v : Fin B → A =>
            if hits (choose x l) v W = true then (1:ℚ) else 0) := by
          apply Round149.mean_mono; intro v
          by_cases h : g x v = l <;> simp [h]
          split_ifs <;> norm_num
        _ ≤ _ := adaptive_guessing B W (choose x l) range)
  calc
    _ ≤ ∑ x, weight x * ((P:ℚ)*((W:ℚ)*B/(Fintype.card A-(W:ℚ)))) := by
      apply Finset.sum_le_sum; intro x _
      apply mul_le_mul_of_nonneg_left _ (positive x)
      convert one x using 1
      apply mean_congr; intro v; split_ifs <;> rfl
    _ = _ := by rw [← Finset.sum_mul,normalized,one_mul]

theorem mean_add {T : Type} [Fintype T] (f h : T → ℚ) :
    mean (fun t => f t + h t) = mean f + mean h := by
  simp [mean,Finset.sum_add_distrib,add_div]

/-- Two independent alphabets. The class can depend jointly on BOTH blocks
and rest. Each class is charged the sum of the two guessing terms. -/
theorem adaptive_guessing_class_two {A K X L : Type}
    [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype X]
    (weight : X → ℚ) (positive : ∀ x, 0 ≤ weight x)
    (normalized : ∑ x, weight x = 1) (B₁ B₂ W₁ W₂ P : Nat)
    (g : X → ((Fin B₁ → A) × (Fin B₂ → K)) → L)
    (count : ∀ x, (classes (g x)).card ≤ P)
    (choose₁ : X → L → List A → Option A)
    (choose₂ : X → L → List K → Option K)
    (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K) :
    (∑ x, weight x * mean (fun q : (Fin B₁ → A) × (Fin B₂ → K) =>
      if hits (choose₁ x (g x q)) q.1 W₁ = true ∨
        hits (choose₂ x (g x q)) q.2 W₂ = true then (1:ℚ) else 0)) ≤
      (P:ℚ)*((W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) +
        (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ))) := by
  have denom₁ : (W₁:ℚ) < Fintype.card A := by exact_mod_cast range₁
  have denom₂ : (W₂:ℚ) < Fintype.card K := by exact_mod_cast range₂
  have one (x : X) := class_sum_bound (g x)
    (fun q => hits (choose₁ x (g x q)) q.1 W₁ = true ∨
      hits (choose₂ x (g x q)) q.2 W₂ = true) P
    ((W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ)))
    (add_nonneg
      (div_nonneg (by positivity) (sub_nonneg.mpr denom₁.le))
      (div_nonneg (by positivity) (sub_nonneg.mpr denom₂.le))) (count x) (by
      intro l _
      calc
        _ ≤ mean (fun q : (Fin B₁ → A) × (Fin B₂ → K) =>
            (if hits (choose₁ x l) q.1 W₁ = true then (1:ℚ) else 0) +
            (if hits (choose₂ x l) q.2 W₂ = true then (1:ℚ) else 0)) := by
          apply Round149.mean_mono; intro q
          by_cases h : g x q = l <;> simp only [h,ite_false,false_and,true_and]
          all_goals split_ifs <;> norm_num <;> simp_all
        _ = mean (fun v : Fin B₁ → A => if hits (choose₁ x l) v W₁ = true then (1:ℚ) else 0) +
            mean (fun w : Fin B₂ → K => if hits (choose₂ x l) w W₂ = true then (1:ℚ) else 0) := by
          rw [mean_add]
          congr 1
          · simpa only [mean_const] using
              (mean_prod (fun (v : Fin B₁ → A) (_w : Fin B₂ → K) =>
                if hits (choose₁ x l) v W₁ = true then (1:ℚ) else 0))
          · simpa only [mean_const] using
              (mean_prod (fun (_v : Fin B₁ → A) (w : Fin B₂ → K) =>
                if hits (choose₂ x l) w W₂ = true then (1:ℚ) else 0))
        _ ≤ _ := add_le_add (adaptive_guessing B₁ W₁ (choose₁ x l) range₁)
          (adaptive_guessing B₂ W₂ (choose₂ x l) range₂))
  calc
    _ ≤ ∑ x, weight x * ((P:ℚ)*
        ((W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ)))) :=
      by
        apply Finset.sum_le_sum; intro x _
        apply mul_le_mul_of_nonneg_left _ (positive x)
        convert one x using 1
        apply mean_congr; intro v; split_ifs <;> rfl
    _ = _ := by rw [← Finset.sum_mul,normalized,one_mul]

#print axioms class_sum_bound
#print axioms adaptive_guessing_class
#print axioms mean_add
#print axioms adaptive_guessing_class_two
end AspisRR.Round150
