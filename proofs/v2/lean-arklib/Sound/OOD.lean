import Sound.Rounds
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Powerset

open Polynomial Finset
open scoped Classical
noncomputable section
namespace V2.Sound

variable {K J Ω : Type} [Field K] [Fintype Ω]

def agree (u v : J → K[X]) (x : K) : Prop :=
  ∀ j, (u j).eval x = (v j).eval x

theorem agreement_roots {u v : J → K[X]} {d : ℕ} (ne : u ≠ v)
    (hu : ∀ j, (u j).natDegree ≤ d) (hv : ∀ j, (v j).natDegree ≤ d) :
    ∃ s : Finset K, s.card ≤ d ∧ ∀ x, agree u v x → x ∈ s := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  let f := u j - v j
  have hn : f ≠ 0 := sub_ne_zero.mpr hj
  refine ⟨f.roots.toFinset, (Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans ((natDegree_sub_le _ _).trans (max_le (hu j) (hv j)))), ?_⟩
  intro x hx
  apply Multiset.mem_toFinset.mpr
  rw [mem_roots hn, IsRoot.def, show f = u j - v j from rfl, eval_sub, hx j, sub_self]

theorem uniform_agreement [Fintype K] {u v : J → K[X]} {d : ℕ} (ne : u ≠ v)
    (hu : ∀ j, (u j).natDegree ≤ d) (hv : ∀ j, (v j).natDegree ≤ d) :
    prob {x | agree u v x} ≤ d / (Fintype.card K : ℚ) := by
  obtain ⟨s, hs, h⟩ := agreement_roots ne hu hv
  apply le_trans (prob_mono (D := s) (fun x hx => h x (mem_filter.mp hx).2))
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)

/-- With r = p a, the mass of a specified output first obtained at try i
is at most r^i a. The finite sum allows rejection after any fixed limit. -/
theorem retry_atom {a r : ℚ} (ha : 0 ≤ a) (hr : 0 ≤ r) (lt : r < 1)
    (n : ℕ) (first : ℕ → Finset Ω) (E : Finset Ω)
    (hit : ∀ w ∈ E, ∃ i ∈ range n, w ∈ first i)
    (law : ∀ i ∈ range n, prob (first i) ≤ r^i * a) :
    prob E ≤ a / (1-r) := by
  apply le_trans (cover _ first _ hit law)
  clear hit law
  have he : r * (a / (1-r)) + a = a / (1-r) := by
    have e := div_mul_cancel₀ a (sub_pos.mpr lt).ne'
    linarith
  induction n with
  | zero => simpa using div_nonneg ha (sub_nonneg.mpr lt.le)
  | succ n ih =>
    rw [sum_range_succ', show (fun i : ℕ => r^(i+1)*a) = (fun i => r*(r^i*a))
      from funext (fun _ => by ring), ← mul_sum, pow_zero, one_mul]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left ih hr) a).trans_eq he

/-- Each successful output is a parameter in K. Exhaustion is none.
The product law is for three separate streams before rejecting duplicates. -/
theorem simultaneous (list : Finset (J → K[X])) {d : ℕ}
    (deg : ∀ u ∈ list, ∀ j, (u j).natDegree ≤ d)
    (X Y Z : Ω → Option K) {c : ℚ} (hc : 0 ≤ c)
    (ax : ∀ x, prob {w | X w = some x} ≤ c)
    (ay : ∀ y, prob {w | Y w = some y} ≤ c)
    (az : ∀ z, prob {w | Z w = some z} ≤ c)
    (ind : ∀ x y z, prob {w | X w = some x ∧ Y w = some y ∧ Z w = some z} =
      prob {w | X w = some x} * prob {w | Y w = some y} * prob {w | Z w = some z})
    (E : Finset Ω) (hit : ∀ w ∈ E, ∃ u ∈ list, ∃ v ∈ list, u ≠ v ∧
      ∃ x y z, X w = some x ∧ Y w = some y ∧ Z w = some z ∧
        agree u v x ∧ agree u v y ∧ agree u v z) :
    prob E ≤ list.card.choose 2 * (d * c)^3 := by
  let D : Finset (J → K[X]) → Finset Ω := fun pair =>
    {w | ∃ x y z, X w = some x ∧ Y w = some y ∧ Z w = some z ∧
      ∀ u ∈ pair, ∀ v ∈ pair, agree u v x ∧ agree u v y ∧ agree u v z}
  rw [← card_powersetCard]
  apply charge _ D
  · intro w hw
    obtain ⟨u,hu,v,hv,hne,x,y,z,hx,hy,hz,h1,h2,h3⟩ := hit w hw
    have sub : ({u,v} : Finset _) ⊆ list := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl|rfl <;> assumption
    refine ⟨{u,v}, mem_powersetCard.mpr ⟨sub, by simp [hne]⟩,
      mem_filter.mpr ⟨mem_univ _,x,y,z,hx,hy,hz,?_⟩⟩
    simp only [mem_insert, mem_singleton, agree] at *
    rintro a (rfl|rfl) b (rfl|rfl) <;> simp [h1,h2,h3]
  intro pair hp
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hp
  obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp size
  have hu : u ∈ ({u,v} : Finset _) := by simp
  have hv : v ∈ ({u,v} : Finset _) := by simp
  obtain ⟨s,hs,h⟩ := agreement_roots ne (deg u (sub hu)) (deg v (sub hv))
  let T := s ×ˢ s ×ˢ s
  let B : K × K × K → Finset Ω := fun t =>
    {w | X w = some t.1 ∧ Y w = some t.2.1 ∧ Z w = some t.2.2}
  have ht : T.card ≤ d^3 := by
    simp only [T, card_product]
    exact (show s.card * (s.card * s.card) = s.card ^ 3 by ring).le.trans
      (Nat.pow_le_pow_left hs 3)
  rw [mul_pow, ← Nat.cast_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (pow_nonneg hc 3))
  apply charge T B
  · intro w hw
    obtain ⟨x,y,z,hx,hy,hz,he⟩ := (mem_filter.mp hw).2
    obtain ⟨h1,h2,h3⟩ := he u hu v hv
    exact ⟨(x,y,z), mem_product.mpr ⟨h _ h1,mem_product.mpr ⟨h _ h2,h _ h3⟩⟩,
      mem_filter.mpr ⟨mem_univ _,hx,hy,hz⟩⟩
  · rintro ⟨x,y,z⟩ _
    dsimp [B]
    rw [ind, pow_succ, sq]
    exact mul_le_mul (mul_le_mul (ax x) (ay y) (by unfold prob; positivity) hc)
      (az z) (by unfold prob; positivity) (mul_nonneg hc hc)

/-- Row 27 with the ambient list cap and degree in rational coordinates. -/
theorem ood469 (list : Finset (J → K[X])) (cap : list.card ≤ 469)
    (deg : ∀ u ∈ list, ∀ j, (u j).natDegree ≤ 1024)
    (X Y Z : Ω → Option K) {c : ℚ} (hc : 0 ≤ c)
    (ax : ∀ x, prob {w | X w = some x} ≤ c)
    (ay : ∀ y, prob {w | Y w = some y} ≤ c)
    (az : ∀ z, prob {w | Z w = some z} ≤ c)
    (ind : ∀ x y z, prob {w | X w = some x ∧ Y w = some y ∧ Z w = some z} =
      prob {w | X w = some x} * prob {w | Y w = some y} * prob {w | Z w = some z})
    (E : Finset Ω) (hit : ∀ w ∈ E, ∃ u ∈ list, ∃ v ∈ list, u ≠ v ∧
      ∃ x y z, X w = some x ∧ Y w = some y ∧ Z w = some z ∧
        agree u v x ∧ agree u v y ∧ agree u v z) :
    prob E ≤ 109746 * (1024 * c)^3 := by
  have h := simultaneous list deg X Y Z hc ax ay az ind E hit
  have size : list.card.choose 2 ≤ 109746 :=
    (Nat.choose_le_choose 2 cap).trans_eq (by rw [Nat.choose_two_right])
  push_cast at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity))

#print axioms ood469
#print axioms retry_atom
#print axioms uniform_agreement
#print axioms simultaneous
end V2.Sound
