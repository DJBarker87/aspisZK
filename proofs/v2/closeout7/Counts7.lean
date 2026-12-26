import Sound7

noncomputable section
namespace V2.Closeout7
open Sound Sound.RO Sound.RO.Exchange Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

def stage : Key Bytes → Option Test
  | .ask t _ _ _ _ => some t
  | _ => none

/-- The base sum has one entry per test. The extra copy allowance also
covers the transcript header, reseeds and squeeze requests. -/
def slots (t : Test) : ℕ :=
  1 + (if t = .equality then 9 else 0) + (if t = .masked then 9 else 0) +
    (if t = .finalRounds then 5 else 0) + (if t = .copy then 1369 else 0)

private theorem slots_sum : ∑ t ∈ tests, (slots t : ℚ) * Sound.cost t = submission := by
  unfold slots submission R
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one,
    add_mul, one_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', all_tests, ite_true]
  ring

variable {L Q k : ℕ}

def Counts (u : User) (L Q k : ℕ) : Prop :=
  L ≤ Q + 1369*k ∧ ∀ y : Words L, ∃ prior : Finset (Fin L),
    prior.card ≤ Q ∧ ∀ t : Test,
      ((univ \ prior).filter fun i => stage (parse (request u i (past i y))) = some t).card ≤
        k * slots t

private theorem split_price (b : Key Bytes) :
    price b = ∑ t ∈ tests, if stage b = some t then Sound.cost t else 0 := by
  cases b <;> simp [price, stage, all_tests]

theorem fits_of_counts {u : User} (counts : Counts u L Q k) : ScheduleFits u L Q k := by
  refine ⟨counts.1, fun y => ?_⟩
  obtain ⟨prior, size, rows⟩ := counts.2 y
  let b := fun i : Fin L => parse (request u i (past i y))
  rw [← sum_sdiff (subset_univ prior), add_comm, allowance]
  apply add_le_add
  · have cap (a : Key Bytes) : price a ≤ readLimit := by
      cases a with
      | ask i _ _ _ _ => exact read_bound i
      | _ => unfold price readLimit unit133; positivity
    refine (sum_le_sum (fun i _ => cap (b i))).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (by unfold readLimit unit133; positivity)
  · rw [← slots_sum, mul_sum]
    simp_rw [split_price]
    rw [sum_comm]
    apply sum_le_sum
    intro t _
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast rows t) (cost_nonneg t)

theorem empty_fits (u : User) : ScheduleFits u 0 0 1 := by
  refine fits_of_counts ⟨Nat.zero_le _, fun _ => ⟨∅, le_rfl, fun t => ?_⟩⟩
  simp

#print axioms fits_of_counts
#print axioms empty_fits
end V2.Closeout7
