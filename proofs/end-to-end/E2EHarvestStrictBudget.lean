import E2EHarvestExactSound

set_option autoImplicit false
noncomputable section
namespace AspisE2E.CostK
open AspisR1 AspisE2E.UtxoConservation

private theorem sq_rate {x b c : Nat} (small : b ≤ 2^100) (cap : x ≤ c*b) :
    (x:ℚ)^2 ≤ (c:ℚ)^2 * 2^100 * (b:ℚ) := by
  have h := Nat.mul_le_mul (cap.trans (Nat.mul_le_mul_left c small)) cap
  have rate : x^2 ≤ c^2 * 2^100 * b := by
    rw [sq]
    exact h.trans_eq (by ring)
  exact_mod_cast rate

/-- The charged SHA budget is w, the verifier count is v and the total
permutation budget is n. The comparison uses the original work b only. -/
theorem exact_budget_small {w v n b : Nat} (one : 1 ≤ b) (small : b ≤ 2^100)
    (sha : w ≤ 11*b) (verifier : v ≤ b) (perm : n ≤ 2097152*b) :
    exactSoundCost w v + epsP2Coll n + epsZeroPreimage n ≤ (b:ℚ) / 2^100 := by
  have pre := sq_rate (x := w + (v+1)*1111) (c := 2233) small (by omega)
  have post := sq_rate (x := w + v*1111) (c := 1122) small (by omega)
  have birthday := sq_rate small perm
  have wq : (w:ℚ) ≤ 11*b := by exact_mod_cast sha
  have vq : (v:ℚ) ≤ b := by exact_mod_cast verifier
  have nq : (n:ℚ) ≤ 2097152*b := by exact_mod_cast perm
  unfold exactSoundCost BinCombinedMerkleCollision.kappa
  norm_num at pre post birthday ⊢
  linarith only [pre, post, birthday, wq, vq, nq, epsP2Coll_le_pow248 n,
    epsZeroPreimage_le_pow247 n, Nat.cast_nonneg (α := ℚ) b]

theorem exact_budget {w v n Q P K : Nat} {m : ℚ} (one : 1 ≤ K)
    (unit : m ≤ 1)
    (sound : m ≤ exactSoundCost w v + epsP2Coll n + epsZeroPreimage n)
    (sha : w ≤ Q + 11*K) (verifier : v ≤ K) (perm : n ≤ P + 2097152*K) :
    m ≤ ((Q:ℚ) + P + K) / 2^100 := by
  rw [← Nat.cast_add, ← Nat.cast_add]
  by_cases small : Q + P + K ≤ 2^100
  · exact sound.trans (exact_budget_small (by omega) small (by omega) (by omega) (by omega))
  apply unit.trans
  rw [one_le_div (by positivity)]
  exact_mod_cast le_of_not_ge small

/-- A one-proof replay with the full verifier envelope already overshoots
the target before adding any Poseidon charges. This is a limitation of the
bound and gives no lower bound on the probability of a forgery. -/
theorem replay_ceiling_gap :
    (1:ℚ) / 2^100 < exactSoundCost 1585 1 := by
  norm_num [exactSoundCost, BinCombinedMerkleCollision.kappa]

#print axioms exact_budget
#print axioms replay_ceiling_gap
end AspisE2E.CostK
