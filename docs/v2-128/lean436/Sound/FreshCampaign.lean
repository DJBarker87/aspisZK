import Sound.Failure

open Finset
open scoped Classical
noncomputable section
namespace V2.Sound

variable {A B Ω : Type} [Fintype A] [Fintype B] [Fintype Ω]

/-- Integrate on the histories that start a particular group. -/
theorem selected (e : Ω ≃ A × B) (start : B → Prop) (D : B → Finset A) {r : ℚ}
    (bound : ∀ b, prob (D b) ≤ r) :
    prob (event fun w => start (e w).2 ∧ (e w).1 ∈ D (e w).2) ≤
      prob (event start) * r := by
  rw [transport e (fun u => start u.2 ∧ u.1 ∈ D u.2), mass_eq, mass_eq,
    Fintype.sum_prod_type, sum_comm, Fintype.card_prod, Nat.cast_mul, ← div_div,
    div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have localLaw (b : B) : prob (event fun a => start b ∧ a ∈ D b) ≤
      (if start b then 1 else 0) * r := by
    by_cases h : start b
    · rw [if_pos h, one_mul, show event (fun a => start b ∧ a ∈ D b) = D b by ext; simp [h]]
      exact bound b
    · simp [event,h,prob]
  simp only [mass_eq] at localLaw
  have t := sum_le_sum (s := univ) fun b _ => localLaw b
  simp only [div_eq_mul_inv, ← sum_mul] at t ⊢
  exact t

def weight (pick : B → Option Test) (i : Test) :=
  prob (event fun b => pick b = some i)

theorem budget [Nonempty B] (pick : B → Option Test) : ∑ i ∈ tests, weight pick i ≤ 1 := by
  simp only [weight, mass_eq, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
  have le (b : B) : (∑ i ∈ tests, @ite ℚ (pick b = some i) (Classical.propDecidable _) 1 0) ≤ 1 := by
    cases h : pick b with
    | none => simp
    | some j => simp [all_tests]
  simpa only [sum_const, card_univ, nsmul_eq_mul, mul_one] using sum_le_sum (s := univ) fun b _ => le b

/-- A fresh trial is a factor of the uniform space. The strategy can depend
on the other factor and, during play, on the preceding draws in this trial. -/
structure Trial (s : Test → Stage) (Ω B : Type) where
  split : Ω ≃ Tape s × B
  moves : B → Strategy s

variable {s : Test → Stage}

def submitted (t : Trial s Ω B) (i : Test) :=
  event fun w => (t.split w).1 ∈ rowEvent s (t.moves (t.split w).2) i

def started (t : Trial s Ω B) (pick : B → Option Test) (i : Test) :=
  event fun w => pick (t.split w).2 = some i ∧
    (t.split w).1 ∈ rowEvent s (t.moves (t.split w).2) i

def loss (bad : Strategy s → Finset (Tape s)) (t : Trial s Ω B) :=
  event fun w => (t.split w).1 ∈ bad (t.moves (t.split w).2)

variable {Q k : ℕ} (external : Fin Q → Trial s Ω B) (pick : Fin Q → B → Option Test)
    (submit : Fin k → Trial s Ω B) (sha : ℕ → Finset Ω)

def campaignLoss (bad : Strategy s → Finset (Tape s)) :=
  (unionAll (fun j => groups (started (external j) (pick j))) ∪
    unionAll (fun j => loss bad (submit j))) ∪ (range (Q+1369*k)).biUnion sha

attribute [-instance] Fintype.decidablePiFintype in
theorem fresh [Nonempty B] (bad : Strategy s → Finset (Tape s))
    (inc : ∀ p, bad p ⊆ groups (rowEvent s p))
    (rows : ∀ p i, prob (rowEvent s p i) ≤ cost i)
    (binding : ∀ i ∈ range (Q+1369*k), prob (sha i) ≤ ((i : ℚ) + 2*((i:ℚ)+1)) / 2^256) :
    prob (campaignLoss external pick submit sha bad) ≤
      Q * readLimit + k * submitLimit + J (Q+1369*k) := by
  apply campaign Q k _ (fun j => started (external j) (pick j))
    (fun j => submitted (submit j)) sha (fun j => weight (pick j))
    (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun j => budget (pick j)) _ _ binding
  · unfold campaignLoss
    apply union_subset_union _ (Subset.refl _)
    apply union_subset_union (Subset.refl _)
    intro w hw
    obtain ⟨j,hj,hb⟩ := mem_biUnion.mp hw
    simp only [loss, occurs] at hb
    have h := inc _ hb
    obtain ⟨i,hi,hrow⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr ⟨i,hi,occurs.mpr hrow⟩⟩
  · exact fun j i => selected (external j).split (fun b => pick j b = some i)
      (fun b => rowEvent s ((external j).moves b) i) (fun _ => rows _ i)
  · exact fun j i => sections (submit j).split
      (fun b => rowEvent s ((submit j).moves b) i) (fun _ => rows _ i)

/-- A selection precedes each fresh read. A submission draws a complete
transcript. The product decompositions specify which randomness is fresh,
and the hash error bound is a separate hypothesis. -/
theorem fresh_campaign {E K : Type} [Field E] [Fintype E] [Field K] [Fintype K]
    (m : Finset E) [Nonempty (Outside m)] (z : E → K) (x : Nodes K)
    (bch25_theorem_4_6 : BCH25_Theorem_4_6 K)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) (inj : Function.Injective z)
    [Nonempty B] (reads : Fin Q → Trial (stage m z x) Ω B)
    (payments : Fin k → Trial (stage m z x) Ω B)
    (binding : ∀ i ∈ range (Q+1369*k), prob (sha i) ≤ ((i : ℚ) + 2*((i:ℚ)+1)) / 2^256) :
    prob (campaignLoss reads pick payments sha (failure m z x)) ≤
      Q * readLimit + k * submitLimit + J (Q+1369*k) := by
    refine fresh (s := stage m z x) reads pick payments sha (failure m z x) ?_ ?_ binding
    · intro p
      have a := accounted m z x p
      exact a
    · exact transcript_rows m z x bch25_theorem_4_6 hf hg hm inj

#print axioms selected
#print axioms budget
#print axioms fresh_campaign
end V2.Sound
