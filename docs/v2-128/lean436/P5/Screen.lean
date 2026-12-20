import P4.Minors
import P5.Rate

noncomputable section
namespace V2.ZK.Honest
open PMF Polynomial
open scoped Classical

variable {A K E : Type} [Fintype A] [Field K] (p : PMF A)

def chance (bad : A → Prop) := avg p (fun i => if bad i then 1 else 0)

theorem subdivide {bad left right : A → Prop} {b c : ℝ}
    (cover : ∀ i, bad i → left i ∨ right i)
    (l : chance p left ≤ b) (r : chance p right ≤ c) : chance p bad ≤ b+c := by
  apply le_trans _ (add_le_add l r)
  unfold chance avg
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  dsimp only
  split_ifs <;> norm_num
  all_goals specialize cover i; tauto

/-- Each nonzero specialised leading coefficient gives a polynomial
test. Charge its distinct roots at the conditional atom bound. -/
structure Screen (p : PMF A) (K E : Type) [Field K] (n d : ℕ) (a : ℝ) where
  degree : Fin n → ℕ
  total : ∑ j, degree j ≤ d
  other : Fin n → A → E
  point : Fin n → A → K
  test : Fin n → E → Polynomial K
  small : ∀ j e, (test j e).natDegree ≤ degree j
  fresh : ∀ j (g : E → K), chance p (fun i => g (other j i) = point j i) ≤ a

variable {n d : ℕ} {a : ℝ}

def Screen.fails (s : Screen p K E n d a) (i : A) :=
  ∃ j, s.test j (s.other j i) ≠ 0 ∧ (s.test j (s.other j i)).eval (s.point j i) = 0

theorem roots (s : Screen p K E n d a) (ha : 0 ≤ a) :
    chance p (Screen.fails p s) ≤ d*a := by
  choose g hg using fun j e => guesses (s.test j e) (s.small j e)
  let I := Σ j, Fin (s.degree j)
  let hit := fun (t : I) (i : A) =>
    if g t.1 (s.other t.1 i) t.2 = s.point t.1 i then (1 : ℝ) else 0
  have nn (i) (t : I) (_ : t ∈ Finset.univ) : 0 ≤ hit t i := by
    unfold hit; split <;> simp
  have upper (i) : (if Screen.fails p s i then (1:ℝ) else 0) ≤ ∑ t, hit t i := by
    split
    · rename_i h
      obtain ⟨j,ne,h⟩ := h
      obtain ⟨k,hk⟩ := hg j (s.other j i) _ ((mem_roots ne).mpr h)
      have le := Finset.single_le_sum (nn i) (Finset.mem_univ (⟨j,k⟩ : I))
      rwa [show hit ⟨j,k⟩ i = 1 from if_pos hk] at le
    · exact Finset.sum_nonneg (nn i)
  calc
    _ ≤ avg p (fun i => ∑ t, hit t i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (upper i) ENNReal.toReal_nonneg
    _ = ∑ t, avg p (hit t) := by
      simp only [avg,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ _ : I, a := Finset.sum_le_sum fun t _ => s.fresh t.1 (fun e => g t.1 e t.2)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ ha
      exact Nat.cast_le.mpr (by simpa [I,Fintype.card_sigma] using s.total)

structure Helpers (p : PMF A) (K : Type) [Field K] (a : ℝ) where
  x : A → K
  y : A → K
  z : A → K
  w : A → K
  first : chance p (fun i => x i = 0) ≤ a
  last : ∀ g : K → K → K → K, chance p (fun i => w i = g (x i) (y i) (z i)) ≤ a

def Helpers.singular (g : Helpers p K a) (i : A) := g.x i * g.w i = g.y i * g.z i

theorem determinant (g : Helpers p K a) :
    chance p (Helpers.singular p g) ≤ 2*a := by
  rw [two_mul]
  refine subdivide p ?_ g.first (g.last (fun x y z => y*z/x))
  intro i he
  by_cases h : g.x i = 0
  · exact .inl h
  · exact .inr ((eq_div_iff h).mpr ((mul_comm _ _).trans he))

#print axioms subdivide
#print axioms roots
#print axioms determinant
end V2.ZK.Honest
