import Sound.Trials
import Sound.Proximity

open Finset Polynomial
open scoped Classical
noncomputable section
namespace V2.Sound

variable {A K : Type} [Fintype A] [Nonempty A] [Field K] [Fintype K]

abbrev Triple (A : Type) := A × A × A

structure Candidates (K : Type) [Field K] where
  list : Finset (Fin 30 → K[X])
  cap : list.card ≤ 469
  deg : ∀ u ∈ list, ∀ j, (u j).natDegree ≤ 1024

def ambiguous (t : Candidates K) (z : A → K) (w : Triple A) : Prop :=
  ∃ u ∈ t.list, ∃ v ∈ t.list, u ≠ v ∧ agree u v (z w.1) ∧
    agree u v (z w.2.1) ∧ agree u v (z w.2.2)

omit [Field K] [Fintype K] in
theorem triple_law (P : K → A → Prop) (x y a : K) :
    prob (event fun w : Triple A => P x w.1 ∧ P y w.2.1 ∧ P a w.2.2) =
      prob (event fun w : Triple A => P x w.1) * prob (event fun w : Triple A => P y w.2.1) *
      prob (event fun w : Triple A => P a w.2.2) ∧
    prob (event fun w : Triple A => P x w.1) = prob (event (P x)) ∧
    prob (event fun w : Triple A => P y w.2.1) = prob (event (P y)) ∧
    prob (event fun w : Triple A => P a w.2.2) = prob (event (P a)) := by
  have first := independent (P x) (fun _ : A × A => True)
  have second := independent (fun _ : A => True) (fun w : A × A => P y w.1 ∧ True)
  have last := independent (fun _ : A => True) (fun w : A × A => True ∧ P a w.2)
  rw [independent (P y) (fun _ : A => True)] at second
  rw [independent (fun _ : A => True) (P a)] at last
  simp only [and_true, true_and, certain, mul_one, one_mul] at first second last
  rw [first, second, last, mul_assoc, independent (P x) (fun w : A × A => P y w.1 ∧ P a w.2),
    independent (P y) (P a)]
  exact ⟨rfl,rfl,rfl,rfl⟩

omit [Fintype K] in
theorem triple_bound (t : Candidates K) (z : A → K) (inj : Function.Injective z)
    (h : 1 / (Fintype.card A : ℚ) ≤ accepted) :
    prob (event (ambiguous t z)) ≤ 109746 * (1024 * accepted)^3 := by
  let P := fun x a => some (z a) = some x
  have le (x) : prob (event (P x)) ≤ accepted := by
    refine le_trans ?_ h
    unfold prob
    apply div_le_div_of_nonneg_right _ (by positivity)
    have size : (event (P x)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [occurs, P, Option.some.injEq] at ha hb
      exact inj (ha.trans hb.symm)
    exact_mod_cast size
  refine ood469 t.list t.cap t.deg (fun w : Triple A => some (z w.1))
    (fun w => some (z w.2.1)) (fun w => some (z w.2.2)) accepted_bound.1
    ?_ ?_ ?_ ?_ _ ?_
  · intro x
    convert (triple_law P x x x).2.1.trans_le (le x) using 2
    apply Finset.ext; intro; simp [P]
  · intro x
    convert (triple_law P x x x).2.2.1.trans_le (le x) using 2
    apply Finset.ext; intro; simp [P]
  · intro x
    convert (triple_law P x x x).2.2.2.trans_le (le x) using 2
    apply Finset.ext; intro; simp [P]
  · intro x y a
    convert (triple_law P x y a).1 using 1 <;>
      simp only [event, P]
  · intro w hw
    obtain ⟨u,hu,v,hv,ne,he⟩ := occurs.mp hw
    exact ⟨u,hu,v,hv,ne,_,_,_,rfl,rfl,rfl,he⟩

structure Nodes (K : Type) where
  x : Circle → K
  y : Line₁ → K
  z : Line₂ → K
  ix : Function.Injective x
  iy : Function.Injective y
  iz : Function.Injective z

abbrev Coeff (K : Type) := Fin 29 → K
abbrev Other (K : Type) (i : Fin 29) := {j // j ≠ i} → K
def rest (i : Fin 29) (w : Coeff K) := ((Equiv.funSplitAt i K) w).2

/-- Choose a free direction before sampling any coefficient. For each setting
of the other coordinates, test the affine discrepancy along this line. -/
abbrev Direction (K : Type) [Field K] := Σ i : Fin 29, Other K i → Polys K 1 1

structure Batch (K : Type) [Field K] where
  line : ∀ i, Other K i → Fin 2 → Circle → K
  checks : Fin 2 × Fin 469 → Direction K

def exceptional (x : Nodes K) (t : Batch K) (w : Coeff K) :=
  ∃ i, ¬ lifts x.x 1024 101951 (t.line i (rest i w)) (w i)

def projected (t : Batch K) (w : Coeff K) :=
  ∃ j, let c := t.checks j
       cancel (c.2 (rest c.1 w)) (w c.1)

theorem batch_bound (bch25_theorem_4_6 : BCH25_Theorem_4_6 K)
    (order : Nat.card K = (2^31-1)^10) (x : Nodes K) (t : Batch K)
    (h : 1 / (Fintype.card K : ℚ) ≤ atom^2) :
    prob (event fun w => exceptional x t w ∨ projected t w) ≤ cost .affineBatch := by
  have len : Fintype.card Circle = 8388608 := by
    simp only [Circle, Line₁, Line₂, Fintype.card_prod, Fintype.card_fin]
  have b (i) := correlated bch25_theorem_4_6 Row.circle order len x.x x.ix (sq_nonneg atom)
    (independent_draw (Equiv.funSplitAt i K) id id Function.injective_id h) (t.line i)
  have c (q : Direction K) :
      prob (event fun w : Coeff K => cancel (q.2 (rest q.1 w)) (w q.1)) ≤ atom^2 := by
    have e := sections (Equiv.funSplitAt q.1 K) (fun r => event (cancel (q.2 r)))
      (fun r => cancels (q.2 r) (sq_nonneg atom) id Function.injective_id h)
    refine le_trans ?_ (e.trans_eq (by simp))
    apply prob_mono
    intro w hw
    simp only [occurs] at *
    exact hw
  have ca : prob (event (exceptional x t)) ≤ 29 * (k0 * (atom^2:ℚ)) := by
    rw [show (29:ℚ) = (↑(univ : Finset (Fin 29)).card : ℚ) by simp]
    apply charge univ _ _ (fun i _ => b i)
    intro w hw
    obtain ⟨i,hi⟩ := occurs.mp hw
    exact ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have cb : prob (event (projected t)) ≤ (2*469) * atom^2 := by
    rw [show (2:ℚ)*469 = (↑(univ : Finset (Fin 2 × Fin 469)).card : ℚ) by simp; norm_num]
    apply charge univ _ _ (fun j _ => c (t.checks j))
    intro w hw
    obtain ⟨j,hj⟩ := occurs.mp hw
    exact ⟨j, mem_univ _, occurs.mpr hj⟩
  apply le_trans _ ((prob_join ca cb).trans_eq (by
    change _ = (29*(k0:ℚ) + 2*469)*atom^2
    rw [add_mul, mul_assoc 29]))
  exact prob_mono (by intro w; simp)

structure Fold (I K : Type) [Field K] where
  channels : Fin 4 → I → K
  discrepancy : Polys K 469 6

theorem fold_bound {I : Type} [Fintype I] (bch25_theorem_4_6 : BCH25_Theorem_4_6 K)
    (order : Nat.card K = (2^31-1)^10) {n d T k : ℕ} (row : Row n d T 3 k)
    (len : Fintype.card I = n) (x : I → K) (inj : Function.Injective x) (t : Fold I K)
    (h : 1 / (Fintype.card K : ℚ) ≤ atom^2) :
    prob (event fun w => ¬ lifts x d T t.channels w ∨ cancel t.discrepancy w) ≤
      ((k:ℚ)+6*469)*atom^2 := by
  have a : prob (event fun w => ¬ lifts x d T t.channels w) ≤ k * (atom^2:ℚ) := by
    unfold prob
    rw [div_eq_mul_inv, ← one_div]
    apply mul_le_mul _ h (by positivity) (by positivity)
    apply Nat.cast_le.mpr
    exact (card_le_card (show event (fun w => ¬ lifts x d T t.channels w) ⊆
      {w ∈ (univ : Finset K) | ¬ lifts x d T t.channels w} by intro w; simp)).trans
      (bch25_theorem_4_6 row order len x inj t.channels)
  have b := cancels t.discrepancy (sq_nonneg atom) id Function.injective_id h
  apply le_trans _ ((prob_join a b).trans_eq (by push_cast; rw [add_mul]))
  exact prob_mono (by intro w; simp)

#print axioms triple_bound
#print axioms batch_bound
#print axioms fold_bound
end V2.Sound
