import Sound.Field
import Sound.OOD
import Sound.Proximity
import Sound.Campaign

open Finset
open scoped Classical
namespace V2.Sound

theorem sha_one : J 1369 ≤ (1/10) * unit133 := by
  have n : ((Nat.choose 1369 2 : ℚ) + 1369 * (1369+1)) ≤ (1/10) * 2^25 := by
    rw [Nat.choose_two_right]
    norm_num
  have h := n.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (by decide : 25 ≤ 123)) (by norm_num))
  unfold J unit133
  rw [show 256 = 123+133 by decide, pow_add, ← div_div, mul_one_div]
  apply div_le_div_of_nonneg_right _ (pow_pos (by norm_num) _).le
  rw [div_le_iff₀ (pow_pos (by norm_num) _)]
  push_cast
  exact h

theorem sha_union {Ω : Type} [Fintype Ω] (n : ℕ) (sha : ℕ → Finset Ω)
    (binding : ∀ i ∈ range n, prob (sha i) ≤ ((i : ℚ) + 2*((i:ℚ)+1)) / 2^256) :
    prob ((range n).biUnion sha) ≤ J n := by
  have h := cover _ sha _ (E := (range n).biUnion sha)
    (fun _ hw => mem_biUnion.mp hw) binding
  exact h.trans_eq (hash_budget n)

/-- A single fresh submission without extra oracle reads. The event E lies
in the union of the fifteen tests and the binding and ordering failures. -/
theorem fresh_submission {Ω : Type} [Fintype Ω] (E : Finset Ω)
    (D : Test → Finset Ω) (sha : ℕ → Finset Ω)
    (rows : ∀ i, prob (D i) ≤ cost i)
    (binding : ∀ i ∈ range 1369, prob (sha i) ≤ ((i : ℚ) + 2*((i:ℚ)+1)) / 2^256)
    (accounted : E ⊆ groups D ∪ (range 1369).biUnion sha) :
    prob E < unit133 := by
  have hd := (one_submission D rows).trans submission_bound
  have hj := (sha_union 1369 sha binding).trans sha_one
  apply ((prob_mono accounted).trans (prob_join hd hj)).trans_lt
  rw [submitLimit, ← add_mul]
  exact mul_lt_of_lt_one_left unit_pos (by norm_num)

#print axioms fresh_submission
#print axioms campaign
#print axioms tower
#print axioms wrong_claim
#print axioms ood469
#print axioms proximity
#print axioms fractional_limits
#print axioms stark_terms
end V2.Sound
