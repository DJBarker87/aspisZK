import E2EHarvestQuadratic

set_option autoImplicit false
noncomputable section

namespace AspisE2E.CostK

open AspisR1 AspisE2E.UtxoConservation

/-- Keep the actual campaign permutation count in both permutation
probability terms. The remaining constant is a certified SHA reserve
under the original work metric. -/
def gapAllowanceAtQueries (work permutations : Nat) : ℚ :=
  (749 / 10000 : ℚ) * (work : ℚ) / 2^100 -
    epsP2Coll permutations - epsZeroPreimage permutations

private theorem square_charge {x b c : Nat} (small : b ≤ 2^100) (cap : x ≤ c*b) :
    (x:ℚ)^2 ≤ (c:ℚ)^2 * 2^100 * (b:ℚ) := by
  have h := Nat.mul_le_mul (cap.trans (Nat.mul_le_mul_left c small)) cap
  have rate : x^2 ≤ c^2 * 2^100 * b := by
    rw [sq]
    exact h.trans_eq (by ring)
  exact_mod_cast rate

theorem sha_cost_le_with_reserve {w v b : Nat} (one : 1 ≤ b) (small : b ≤ 2^100)
    (sha : w ≤ 11*b) (verifier : v ≤ b) :
    exactSoundCost w v + (749 / 10000 : ℚ) * (b:ℚ) / 2^100 ≤ (b:ℚ) / 2^100 := by
  have pre := square_charge (x := w + (v+1)*1111) (c := 2233) small (by omega)
  have post := square_charge (x := w + v*1111) (c := 1122) small (by omega)
  have wq : (w:ℚ) ≤ 11*b := by exact_mod_cast sha
  have vq : (v:ℚ) ≤ b := by exact_mod_cast verifier
  unfold exactSoundCost BinCombinedMerkleCollision.kappa
  norm_num at pre post ⊢
  linarith only [pre, post, wq, vq, Nat.cast_nonneg (α := ℚ) b]

/-- A uniform floor for the query-sensitive allowance over the entire
original permutation room. The linear preimage term uses a square-root
bound on the query count, obtained from (n - 2^71)^2 ≥ 0. -/
theorem gapAllowanceAtQueries_floor {b n : Nat} (one : 1 ≤ b)
    (permutation : n^2 ≤ 2^142*b) :
    (7 / 250 : ℚ) * (b:ℚ) / 2^100 ≤ gapAllowanceAtQueries b n := by
  have positive : (1:ℚ) ≤ (b:ℚ) := by exact_mod_cast one
  have square : (n:ℚ)^2 ≤ 2^142 * (b:ℚ) := by exact_mod_cast permutation
  have linear : (n:ℚ) ≤ (2:ℚ)^71 * (b:ℚ) := by
    have young := sq_nonneg ((n:ℚ) - (2:ℚ)^71)
    norm_num at young square ⊢
    nlinarith only [young, positive, square]
  have coll := epsP2Coll_le_pow248 n
  have preimage := epsZeroPreimage_le_pow247 n
  unfold gapAllowanceAtQueries
  norm_num at square linear coll preimage ⊢
  linarith only [square, linear, coll, preimage, Nat.cast_nonneg (α := ℚ) b]

/-- An unchanged-work bound with the actual permutation residual. It
uses the unit ceiling on the same large-work branch as gap_budget. -/
theorem gap_budget_at_queries {w v n Q P K : Nat} {m loss : ℚ} (one : 1 ≤ K)
    (unit : m ≤ 1)
    (sound : m ≤ exactSoundCost w v + epsP2Coll n + epsZeroPreimage n + loss)
    (allowance : Q + P + K ≤ 2^100 → loss ≤ gapAllowanceAtQueries (Q+P+K) n)
    (sha : w ≤ Q+11*K) (verifier : v ≤ K) :
    m ≤ ((Q:ℚ) + P + K) / 2^100 := by
  rw [← Nat.cast_add, ← Nat.cast_add]
  by_cases small : Q+P+K ≤ 2^100
  · have reserve := sha_cost_le_with_reserve (b := Q+P+K) (by omega) small
      (w := w) (v := v) (by omega) (by omega)
    have room := allowance small
    unfold gapAllowanceAtQueries at room
    linarith only [reserve, room, sound]
  · apply unit.trans
    rw [one_le_div (by positivity)]
    exact_mod_cast le_of_not_ge small

theorem gap_budget_uniform_sharper {w v n Q P K : Nat} {m loss : ℚ} (one : 1 ≤ K)
    (unit : m ≤ 1)
    (sound : m ≤ exactSoundCost w v + epsP2Coll n + epsZeroPreimage n + loss)
    (allowance : Q+P+K ≤ 2^100 → loss ≤ (7/250:ℚ) * ((Q:ℚ)+P+K) / 2^100)
    (sha : w ≤ Q+11*K) (verifier : v ≤ K) (permutation : permutationRoom (Q+P+K) n) :
    m ≤ ((Q:ℚ) + P + K) / 2^100 := by
  apply gap_budget_at_queries one unit sound _ sha verifier
  intro small
  have allowed := allowance small
  rw [← Nat.cast_add, ← Nat.cast_add] at allowed
  exact allowed.trans (gapAllowanceAtQueries_floor (by omega) (permutation small))

#print axioms gapAllowanceAtQueries_floor
#print axioms gap_budget_at_queries
#print axioms gap_budget_uniform_sharper
end AspisE2E.CostK
