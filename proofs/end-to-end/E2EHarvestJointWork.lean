import E2EHarvestQuadratic
import AspisRR132WindowBudget
set_option autoImplicit false
noncomputable section
namespace AspisE2E.CostK
open AspisR1 AspisE2E.UtxoConservation AspisRR.Round132
open AspisV8R19.DuplexFrames

/-- Charge each own query, including repeats and the SHA padding blocks. -/
def ownCompressions {α : Type} (reads : List (Bytes × α)) : Nat :=
  (reads.map fun r => compressionCalls r.1.length).sum

theorem own_reads_le {α : Type} (reads : List (Bytes × α)) :
    reads.length ≤ ownCompressions reads := by
  induction reads with
  | nil => exact le_rfl
  | cons r rs ih =>
    simp only [List.length_cons, ownCompressions, List.map_cons, List.sum_cons] at *
    have := read_le_compressions r.1.length
    omega

private theorem joint_square {x b c : Nat} (small : b ≤ 2^100) (cap : x ≤ c*b) :
    (x:ℚ)^2 ≤ (c:ℚ)^2 * 2^100 * (b:ℚ) := by
  have h := Nat.mul_le_mul (cap.trans (Nat.mul_le_mul_left c small)) cap
  have rate : x^2 ≤ c^2 * 2^100 * b := by
    rw [sq]
    exact h.trans_eq (by ring)
  exact_mod_cast rate


/-- The same total cap t may be reached by different mixes of work on
different histories. Use all three individual maxima without charging 3t.
The sufficient birthday condition is tighter than for separate budgets. -/
theorem joint_work_budget {t n : Nat} {m : ℚ} (positive : 1 ≤ t)
    (unit : m ≤ 1)
    (raw : m ≤ exactSoundCost (t + 11*t) t + epsP2Coll n + epsZeroPreimage n)
    (room : t ≤ 2^100 → n^2 ≤ 2^140 * t) : m ≤ (t:ℚ) / 2^100 := by
  by_cases small : t ≤ 2^100
  · have pre := joint_square (x := t + 11*t + (t+1)*1111) (c := 2234) small (by omega)
    have post := joint_square (x := t + 11*t + t*1111) (c := 1123) small (by omega)
    have square : (n:ℚ)^2 ≤ 2^140*(t:ℚ) := by exact_mod_cast room small
    have one : (1:ℚ) ≤ t := by exact_mod_cast positive
    have linear : (n:ℚ) ≤ (2:ℚ)^70 * (t:ℚ) := by
      have young := sq_nonneg ((n:ℚ) - (2:ℚ)^70)
      norm_num at young square ⊢
      nlinarith only [young, one, square]
    apply raw.trans
    unfold exactSoundCost BinCombinedMerkleCollision.kappa
    norm_num at pre post square linear ⊢
    linarith only [pre, post, square, linear, epsP2Coll_le_pow248 n,
      epsZeroPreimage_le_pow247 n, Nat.cast_nonneg (α := ℚ) t]
  apply unit.trans
  rw [one_le_div (by positivity)]
  exact_mod_cast le_of_not_ge small

#print axioms own_reads_le
#print axioms joint_work_budget
end AspisE2E.CostK
