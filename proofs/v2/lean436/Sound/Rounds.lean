import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Polynomial Finset
open scoped Classical
noncomputable section
namespace V2.Sound

variable {Ω K I : Type} [Fintype Ω]

/-- Uniform finite tapes. A sampler may map many tapes to one output. -/
def prob (E : Finset Ω) : ℚ := E.card / (Fintype.card Ω : ℚ)

theorem prob_mono {E D : Finset Ω} (h : E ⊆ D) : prob E ≤ prob D :=
  div_le_div_of_nonneg_right (by exact_mod_cast card_le_card h) (by positivity)

theorem cover {E : Finset Ω} (s : Finset I) (D : I → Finset Ω) (cost : I → ℚ)
    (h : ∀ w ∈ E, ∃ i ∈ s, w ∈ D i) (hc : ∀ i ∈ s, prob (D i) ≤ cost i) :
    prob E ≤ ∑ i ∈ s, cost i := by
  apply le_trans (prob_mono (D := s.biUnion D) (fun w hw => mem_biUnion.mpr (h w hw)))
  apply le_trans _ (sum_le_sum hc)
  unfold prob
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_biUnion_le) (by positivity)

theorem charge {E : Finset Ω} (s : Finset I) (D : I → Finset Ω) {c : ℚ}
    (h : ∀ w ∈ E, ∃ i ∈ s, w ∈ D i) (hc : ∀ i ∈ s, prob (D i) ≤ c) :
    prob E ≤ s.card * c := by
  simpa only [sum_const, nsmul_eq_mul] using cover s D (fun _ => c) h hc

/-- Conditional maximum atom on every fibre of the past, including empty fibres. -/
def Fresh [Fintype I] (past : Ω → I) (draw : Ω → K) (a : ℚ) : Prop :=
  ∀ i x, prob {w | past w = i ∧ draw w = x} ≤ a * prob {w | past w = i}

theorem adaptive [Nonempty Ω] [Fintype I] {past : Ω → I} {draw : Ω → K}
    {a : ℚ} (ha : 0 ≤ a) (law : Fresh past draw a) (bad : I → Finset K)
    {d : ℕ} (size : ∀ i, (bad i).card ≤ d) {E : Finset Ω}
    (hit : ∀ w ∈ E, draw w ∈ bad (past w)) : prob E ≤ d * a := by
  let D := fun i => E.filter (fun w => past w = i)
  let P := fun i => prob {w | past w = i}
  have total : ∑ i, P i = 1 := by
    unfold P prob
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter univ univ past]
    simp [Fintype.card_ne_zero]
  have bound (i : I) : prob (D i) ≤ d * a * P i := by
    rw [mul_assoc]
    have hi : 0 ≤ P i := by unfold P prob; positivity
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (size i)) (mul_nonneg ha hi))
    apply charge (bad i) (fun x => {w | past w = i ∧ draw w = x}) _ (fun x _ => law i x)
    intro w hw
    obtain ⟨hw, he⟩ := mem_filter.mp hw
    exact ⟨draw w, he ▸ hit w hw, mem_filter.mpr ⟨mem_univ _, he, rfl⟩⟩
  apply le_trans (cover univ D (fun i => d * a * P i)
    (fun w hw => ⟨past w, mem_univ _, mem_filter.mpr ⟨hw, rfl⟩⟩) (fun i _ => bound i))
  rw [← mul_sum, total, mul_one]

theorem atom_hit {E : Finset Ω} {draw : Ω → K} {a : ℚ} (ha : 0 ≤ a)
    (law : ∀ x, prob {w | draw w = x} ≤ a) (s : Finset K) {d : ℕ}
    (size : s.card ≤ d) (hit : ∀ w ∈ E, draw w ∈ s) :
    prob E ≤ d * a := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) ha)
  exact charge s (fun x => {w | draw w = x})
    (fun w hw => ⟨_, hit w hw, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩) (fun x _ => law x)

variable [Field K]

theorem root_count {f : K[X]} (hf : f ≠ 0) {d : ℕ} (hd : f.natDegree ≤ d)
    (s : Finset K) (hz : ∀ x ∈ s, f.eval x = 0) : s.card ≤ d :=
  (card_le_degree_of_subset_roots (p := f) (Z := s)
    (fun x hx => (mem_roots hf).mpr (hz x hx))).trans hd

theorem uniform_root [Fintype K] {f : K[X]} (hf : f ≠ 0) {d : ℕ}
    (hd : f.natDegree ≤ d) :
    prob {x | f.eval x = 0} ≤ d / (Fintype.card K : ℚ) := by
  unfold prob
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (root_count hf hd _ (fun _ hx => (mem_filter.mp hx).2))

/-- At each prefix the prover and true round polynomials have unequal Boolean sums
when the incoming claim is false. Equal sums incur no charge here. -/
theorem masked_rounds [Nonempty Ω] [Fintype I] {L : ℕ} (past : Fin 10 → Ω → I)
    (draw : Fin 10 → Ω → K) {a : ℚ} (ha : 0 ≤ a)
    (law : ∀ r, Fresh (past r) (draw r) a)
    (sent : Fin 10 → I → K[X]) (truth : Fin 10 → Fin L → I → K[X])
    (deg : ∀ r j i, (sent r i - truth r j i).natDegree ≤ 27)
    (E : Finset Ω) (hit : ∀ w ∈ E, ∃ r j,
      let f := sent r (past r w) - truth r j (past r w)
      f.eval 0 + f.eval 1 ≠ 0 ∧ f.eval (draw r w) = 0) :
    prob E ≤ 270 * L * a := by
  let f := fun (u : Fin 10 × Fin L) i => sent u.1 i - truth u.1 u.2 i
  let bad := fun u i => (f u i).roots.toFinset
  let D : Fin 10 × Fin L → Finset Ω := fun u => {w | draw u.1 w ∈ bad u (past u.1 w)}
  have b (u : Fin 10 × Fin L) : prob (D u) ≤ (27 : ℕ) * a :=
    adaptive ha (law u.1) (bad u) (fun i =>
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (deg _ _ i)))
      (fun _ hw => (mem_filter.mp hw).2)
  have h : prob E ≤ (univ : Finset (Fin 10 × Fin L)).card * ((27 : ℕ) * a) := by
    apply charge univ D _ (fun i _ => b i)
    intro w hw
    obtain ⟨r, j, hne, hz⟩ := hit w hw
    have hn : f (r,j) (past r w) ≠ 0 := by
      intro he
      change (f (r,j) (past r w)).eval 0 + (f (r,j) (past r w)).eval 1 ≠ 0 at hne
      simp [he] at hne
    exact ⟨(r,j), mem_univ _, mem_filter.mpr ⟨mem_univ _,
      Multiset.mem_toFinset.mpr ((mem_roots hn).mpr hz)⟩⟩
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h
  exact h.trans_eq (by ring)

/-- The row 17–26 event written with the incoming claim, sent message and
true partial sum. Each of the two degree bounds is imposed separately. -/
theorem wrong_claim [Nonempty Ω] [Fintype I] {L : ℕ} (cap : L ≤ 469)
    (past : Fin 10 → Ω → I) (draw : Fin 10 → Ω → K) {a : ℚ} (ha : 0 ≤ a)
    (law : ∀ r, Fresh (past r) (draw r) a)
    (sent : Fin 10 → I → K[X]) (truth : Fin 10 → Fin L → I → K[X])
    (ds : ∀ r i, (sent r i).natDegree ≤ 27)
    (dt : ∀ r j i, (truth r j i).natDegree ≤ 27)
    (E : Finset Ω) (hit : ∀ w ∈ E, ∃ r j, ∃ claim : K,
      let u := sent r (past r w)
      let v := truth r j (past r w)
      u.eval 0 + u.eval 1 = claim ∧ v.eval 0 + v.eval 1 ≠ claim ∧
        u.eval (draw r w) = v.eval (draw r w)) :
    prob E ≤ 270 * 469 * a := by
  have degree := fun r j i => (natDegree_sub_le _ _).trans (max_le (ds r i) (dt r j i))
  apply le_trans (masked_rounds past draw ha law sent truth degree E ?_)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast cap) (by positivity)) ha
  intro w hw
  obtain ⟨r,j,claim,hs,ht,he⟩ := hit w hw
  refine ⟨r,j,?_,?_⟩
  · rw [eval_sub, eval_sub, sub_add_sub_comm, hs]
    exact sub_ne_zero.mpr ht.symm
  · rw [eval_sub, he, sub_self]

#print axioms wrong_claim
#print axioms cover
#print axioms adaptive
#print axioms uniform_root
#print axioms masked_rounds
end V2.Sound
