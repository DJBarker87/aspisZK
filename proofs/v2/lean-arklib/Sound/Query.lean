import Sound.Rounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Polynomial.BigOperators

open Polynomial Finset
open scoped Classical
noncomputable section
namespace V2.Sound

def N : ℕ := 2097152
def H : ℚ := (Nat.choose 25487 21 : ℚ) / Nat.choose N 21

variable {Ω K I : Type} [Fintype Ω]

/-- Conditional on a fixed common support, each completed subset has mass
at most the reciprocal of the number of subsets. Incomplete scans reject. -/
theorem sampling {S : Finset I} (hs : S.card ≤ 25487)
    (q : Ω → Finset I) (law : ∀ t : Finset I, t.card = 21 →
      prob {w | q w = t} ≤ 1 / (Nat.choose N 21 : ℚ))
    (E : Finset Ω) (hit : ∀ w ∈ E, q w ⊆ S ∧ (q w).card = 21) :
    prob E ≤ H := by
  have size : (S.powersetCard 21).card ≤ Nat.choose 25487 21 := by
    rw [card_powersetCard]
    exact Nat.choose_le_choose 21 hs
  unfold H
  rw [← mul_one_div]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size)
    (div_nonneg zero_le_one (Nat.cast_nonneg _)))
  exact charge _ (fun t => {w | q w = t})
    (fun w hw => ⟨q w, mem_powersetCard.mpr (hit w hw), mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
    (fun t ht => law t (mem_powersetCard.mp ht).2)

def k0 : ℕ := 529212457110552515
def k1 : ℕ := 399246391137247107
def k2 : ℕ := 101599241861691146

inductive Row : ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | circle : Row 8388608 1024 101951 1 k0
  | first : Row 2097152 255 25488 3 k1
  | second : Row 524288 63 6372 3 k2

theorem prob_join {A B : Finset Ω} {a b : ℚ}
    (hp : prob A ≤ a) (hq : prob B ≤ b) : prob (A ∪ B) ≤ a + b := by
  apply le_trans _ (add_le_add hp hq)
  unfold prob
  rw [← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_union_le _ _)) (Nat.cast_nonneg _)

theorem union29 {D : Fin 29 → Finset Ω} {b : ℚ} (h : ∀ j, prob (D j) ≤ b) :
    prob (univ.biUnion D) ≤ 29 * b := by
  simpa only [card_univ, Fintype.card_fin, Nat.cast_ofNat] using
    charge univ D (E := univ.biUnion D) (fun _ hw => mem_biUnion.mp hw) (fun j _ => h j)

variable [Field K]

def fits (x : I → K) (d : ℕ) (A : Finset I) (u : I → K) : Prop :=
  ∃ f : K[X], f.natDegree ≤ d ∧ ∀ i ∈ A, f.eval (x i) = u i

def mix {D : ℕ} (u : Fin (D+1) → I → K) (z : K) (i : I) :=
  ∑ j, z ^ j.val * u j i

def lifts {D : ℕ} (x : I → K) (d T : ℕ) (u : Fin (D+1) → I → K) (z : K) : Prop :=
  ∀ A : Finset I, T ≤ A.card → fits x d A (mix u z) → ∀ j, fits x d A (u j)

/-- BCH+25, Theorem 4.6, ECCC TR25-169, pp. 28–29, specialised to Row.
The RS dimension is d+1. In all three rows m = 10, h = m+1/2,
ρ = d/n and γ = 1-T/n. With curve degree D the cap is
floor (D ((2h^5+3hγρ)n/(3ρ)+h)/√ρ), as evaluated in proof128.py.
The exceptional set precedes the choice of A. -/
def BCH25_Theorem_4_6 (K : Type) [Field K] [Fintype K] : Prop :=
  ∀ {I : Type} [Fintype I] {n d T D cap : ℕ}, Row n d T D cap →
    Nat.card K = (2^31-1)^10 → Fintype.card I = n → ∀ x : I → K, Function.Injective x →
    ∀ u : Fin (D+1) → I → K, ({z | ¬ lifts x d T u z} : Finset K).card ≤ cap

theorem correlated [Fintype K] [Fintype I] [Nonempty Ω]
    (bch25_theorem_4_6 : BCH25_Theorem_4_6 K)
    {n d T D cap : ℕ} (row : Row n d T D cap) (order : Nat.card K = (2^31-1)^10)
    (length : Fintype.card I = n) (x : I → K) (inj : Function.Injective x)
    {P : Type} [Fintype P] {past : Ω → P} {z : Ω → K} {b : ℚ} (hb : 0 ≤ b)
    (law : Fresh past z b) (words : P → Fin (D+1) → I → K) :
    prob {w ∈ (univ : Finset Ω) | ¬ lifts x d T (words (past w)) (z w)} ≤ cap * b := by
  apply adaptive hb law (fun i => {t | ¬ lifts x d T (words i) t})
  · exact fun i => bch25_theorem_4_6 row order length x inj (words i)
  · exact fun _ hw => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩

abbrev Line₂ := Fin 524288
abbrev Line₁ := Line₂ × Fin 4
abbrev Circle := Line₁ × Fin 4

/-- Undo both cubics on the same S. The two reassembly hypotheses describe
the inverse changes of basis on four-point fibres. -/
theorem backwards (x₁ : Line₁ → K) (x₂ : Line₂ → K)
    (u : Fin 4 → Line₁ → K) (v : Fin 4 → Line₂ → K)
    (α β : K) (V : Line₁ → K) (f : K[X]) (hf : f.natDegree ≤ 63)
    (S : Finset Line₁) (hs : 25488 ≤ S.card)
    (test₁ : ∀ i ∈ S, mix u α i = V i)
    (test₂ : ∀ i ∈ S, mix v β i.1 = f.eval (x₂ i.1))
    (good₁ : lifts x₁ 255 25488 u α) (good₂ : lifts x₂ 63 6372 v β)
    (reassemble : ∀ A, (∀ j, fits x₂ 63 A (v j)) → fits x₁ 255 (A ×ˢ univ) V)
    (x₀ : Circle → K) (batch : Circle → K)
    (circle : (∀ j, fits x₁ 255 S (u j)) → fits x₀ 1024 (S ×ˢ univ) batch) :
    101951 ≤ (S ×ˢ (univ : Finset (Fin 4))).card ∧ fits x₀ 1024 (S ×ˢ univ) batch := by
  let A := S.image Prod.fst
  have sub : S ⊆ A ×ˢ (univ : Finset (Fin 4)) := fun i hi =>
    mem_product.mpr ⟨mem_image_of_mem _ hi, mem_univ _⟩
  have size := card_le_card sub
  simp only [card_product, card_univ, Fintype.card_fin] at size
  have h₂ : fits x₂ 63 A (mix v β) := by
    refine ⟨f,hf,?_⟩
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (test₂ i hi).symm
  obtain ⟨g,hg,eg⟩ := reassemble A (good₂ A (by omega) h₂)
  refine ⟨by rw [card_product, card_univ, Fintype.card_fin]; omega, ?_⟩
  exact circle (good₁ S hs ⟨g,hg,fun i hi => (eg i (sub hi)).trans (test₁ i hi).symm⟩)

/-- Fixing all free coefficients except j gives the j-th line.
The constant column follows by subtracting the other 29 interpolants. -/
theorem affine (x : Circle → K) (A : Finset Circle) (ha : 101951 ≤ A.card)
    (W : Circle → K) (U : Fin 29 → Circle → K) (g : Fin 29 → K)
    (batch : Circle → K) (eq : ∀ i, batch i = W i + ∑ j, g j * U j i)
    (line : Fin 29 → Fin 2 → Circle → K)
    (dir : ∀ j, line j 1 = U j) (at_g : ∀ j, mix (line j) (g j) = batch)
    (good : ∀ j, lifts x 1024 101951 (line j) (g j))
    (hb : fits x 1024 A batch) :
    fits x 1024 A W ∧ ∀ j, fits x 1024 A (U j) := by
  have all : ∀ j, fits x 1024 A (U j) := fun j =>
    dir j ▸ good j A ha (by rw [at_g]; exact hb) 1
  refine ⟨?_, all⟩
  unfold fits at all
  choose f hf ef using all
  obtain ⟨b, db, eb⟩ := hb
  refine ⟨b - ∑ j, C (g j) * f j, (natDegree_sub_le _ _).trans (max_le db ?_), ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_C_mul_le _ _).trans (hf j)
  · intro i hi
    rw [eval_sub, eb i hi, eq, eval_finsetSum]
    simp only [eval_mul, eval_C, fun j => ef j i hi, add_sub_cancel_right]

/-- One line for each free coefficient, then the two cubics. Each past
may include the other 28 coefficients or previous fold challenges. -/
theorem lift_cost [Fintype K] [Nonempty Ω]
    (bch25_theorem_4_6 : BCH25_Theorem_4_6 K) (order : Nat.card K = (2^31-1)^10)
    {I₀ I₁ I₂ : Type} [Fintype I₀] [Fintype I₁] [Fintype I₂]
    (len : Fintype.card I₀ = 8388608) (len₁ : Fintype.card I₁ = 2097152)
    (len₂ : Fintype.card I₂ = 524288)
    (x₀ : I₀ → K) (x₁ : I₁ → K) (x₂ : I₂ → K)
    (i₀ : Function.Injective x₀) (i₁ : Function.Injective x₁) (i₂ : Function.Injective x₂)
    {P : Type} [Fintype P] {b : ℚ} (hb : 0 ≤ b)
    (past : Fin 29 → Ω → P) (s t : Ω → P)
    (g : Fin 29 → Ω → K) (α β : Ω → K)
    (h : ∀ j, Fresh (past j) (g j) b) (h₁ : Fresh s α b) (h₂ : Fresh t β b)
    (line : Fin 29 → P → Fin 2 → I₀ → K)
    (u : P → Fin 4 → I₁ → K) (v : P → Fin 4 → I₂ → K) :
    prob ((univ.biUnion fun j => {w ∈ (univ : Finset Ω) | ¬ lifts x₀ 1024 101951 (line j (past j w)) (g j w)}) ∪
      ({w ∈ (univ : Finset Ω) | ¬ lifts x₁ 255 25488 (u (s w)) (α w)} ∪ {w ∈ (univ : Finset Ω) | ¬ lifts x₂ 63 6372 (v (t w)) (β w)}))
      ≤ 29 * (k0 * b) + (k1 * b + k2 * b) := by
  have c₀ := fun j => correlated bch25_theorem_4_6 Row.circle order len x₀ i₀ hb (h j) (line j)
  have c₁ := correlated bch25_theorem_4_6 Row.first order len₁ x₁ i₁ hb h₁ u
  have c₂ := correlated bch25_theorem_4_6 Row.second order len₂ x₂ i₂ hb h₂ v
  exact prob_join (union29 c₀) (prob_join c₁ c₂)

#print axioms affine
#print axioms lift_cost
#print axioms sampling
#print axioms correlated
#print axioms backwards
end V2.Sound
