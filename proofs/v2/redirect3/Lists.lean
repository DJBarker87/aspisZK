import unlink.Bound

noncomputable section
namespace V2Model.Redirect3.Ideal
open FG.Capacity FG.Unlink Finset
open scoped Classical
set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {A I K D V B P : Type} [Fintype A] [Fintype I] [Fintype K] [Fintype D]
  [Fintype V] [Fintype B] (G : Game A I K D V B P)

/- Adapt FG.Capacity.lower and probability to accept a count of excluded
assignments. A single transcript can now supply an entire batch of guesses. -/
private theorem manyLower (R : ℕ)
    (size : ∀ t ∈ transcripts G, (Fintype.card (K → D) - (candidates G t).card) *
       Fintype.card D ≤ R * Fintype.card (K → D)) :
    (Fintype.card D - R) * Fintype.card (K → D) *
      (Fintype.card V * Fintype.card (Equiv.Perm A)) ≤
      Fintype.card D * Fintype.card (I → A) * (misses G).card := by
  refine le_trans ?_ (Nat.mul_le_mul_left _ (inject G))
  rw [← partition G,blocks,card_sigma,Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro t ht
  have h := size t ht
  have cnt : (Fintype.card D - R) * Fintype.card (K → D) ≤
      Fintype.card D * (candidates G t).card := by
    have b := h
    rw [Nat.sub_mul,mul_comm _ (Fintype.card D),mul_comm _ (Fintype.card D)] at b
    rw [Nat.sub_mul]
    omega
  refine (Nat.mul_le_mul_right _ cnt).trans ?_
  rw [mul_assoc, mul_assoc, card_sigma]
  apply Nat.mul_le_mul_left
  rw [Finset.mul_sum, ← Nat.nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro h hh
  exact completions _ _ _ (mem_filter.mp hh).2.1

/-- Count every sample without a consistent run as a loss for privacy. -/
private theorem manyProbability [Nonempty A] (R : ℕ)
    (split : Fintype.card (K → D) * Fintype.card V =
      Fintype.card B * Fintype.card (I → A))
    (size : ∀ t ∈ transcripts G, (Fintype.card (K → D) - (candidates G t).card) *
       Fintype.card D ≤ R * Fintype.card (K → D)) :
    ((misses G)ᶜ).card * Fintype.card D ≤ R * Fintype.card (Equiv.Perm A × B) := by
  have h := manyLower G R size
  have ht : (Fintype.card D - R) * Fintype.card (Equiv.Perm A × B) ≤
      Fintype.card D * (misses G).card := by
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := I → A))
    rw [Fintype.card_prod]
    refine le_trans ?_ (h.trans_eq (by ring))
    rw [← mul_assoc, mul_assoc (Fintype.card D - R) (Fintype.card (K → D)),← mul_assoc (Fintype.card (K → D)),split]
    exact le_of_eq (by ring)
  rw [card_compl, Nat.sub_mul, mul_comm _ (Fintype.card D), mul_comm _ (Fintype.card D)]
  rw [Nat.sub_mul] at ht
  omega


variable {h k : ℕ}
abbrev Guess (V P D : Type) (k : ℕ) := V → P → Fin k → Option D

def batch (port : Fin h → K) (a : Guess V P D k) : Game A I K D V B P :=
  { G with win := fun v p w => ∃ i j, a v p i = some (w (port j)) }

omit [Fintype A] [Fintype B] [Fintype I] [Fintype V] in
theorem guesses (a : Fin k → Option D) (port : Fin h → K) :
    (univ.filter (fun w : K → D => ∃ i j, a i = some (w (port j)))).card * Fintype.card D ≤
      k*h*Fintype.card (K → D) := by
  let T := Fin k × Fin h
  let hit (t : T) (w : K → D) := a t.1 = some (w (port t.2))
  have one (t : T) : Single (hit t) := by
    refine ⟨port t.2,fun w u e s r => funext fun i => ?_⟩
    by_cases m : i = port t.2
    · subst i
      exact Option.some.inj (s.symm.trans r)
    · exact e i m
  have sub : univ.filter (fun w : K → D => ∃ i j, a i = some (w (port j))) ⊆
      univ.biUnion fun t => @filter _ (hit t) (fun _ => Classical.propDecidable _) univ := by
    intro w hw
    obtain ⟨i,j,eq⟩ := (mem_filter.mp hw).2
    refine mem_biUnion.mpr ⟨(i,j),mem_univ _,?_⟩
    simp only [mem_filter,mem_univ,true_and]
    exact eq
  refine (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [Finset.sum_mul]
  simpa only [sum_const,card_univ,smul_eq_mul,T,Fintype.card_prod,Fintype.card_fin] using!
    sum_le_sum (s := univ) (fun t => fun _ => thin (hit t) (one t))

/-- Charge endpoint coincidences once, then compare k answers with h key slots. -/
theorem listBound [Nonempty A] [Nonempty B] [Nonempty D]
    (port : Fin h → K) (a : Guess V P D k) (R : ℕ)
    (sz : Nat.card (K → D) * Nat.card V = Nat.card B * Nat.card (I → A))
    (ctrl : Controlled G R) :
    chance ((misses (batch G port a))ᶜ) ≤ ((R + k*h : ℕ) : ℝ) / Fintype.card D := by
  have count : ((misses (batch G port a))ᶜ).card * Fintype.card D ≤
      (R+k*h)*Fintype.card (Equiv.Perm A × B) := by
    refine manyProbability _ _ (by simpa only [Nat.card_eq_fintype_card] using sz) ?_
    intro t ht
    let bad := univ.filter (fun w : K → D => ∃ i j, a t.1 t.2 i = some (w (port j)))
    have sub : (candidates (batch G port a) t)ᶜ ⊆ (candidates G t)ᶜ ∪ bad := by
      intro w hw
      by_cases e : w ∈ candidates G t
      · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
        exact Classical.byContradiction fun no => mem_compl.mp hw
          (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp e).2.1,no⟩)
      · exact mem_union_left _ (mem_compl.mpr e)
    rw [← card_compl, Nat.add_mul]
    refine (Nat.mul_le_mul_right _ ((card_le_card sub).trans (card_union_le _ _))).trans ?_
    rw [Nat.add_mul,card_compl]
    exact Nat.add_le_add ((hidden (G.log t.2) _ _ _ (ctrl.regular t ht)).trans
      (Nat.mul_le_mul_right _ (ctrl.cap t ht))) (guesses _ _)
  unfold chance
  rw [Nat.card_eq_fintype_card]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by exact_mod_cast count)

#print axioms guesses
#print axioms listBound
end V2Model.Redirect3.Ideal
