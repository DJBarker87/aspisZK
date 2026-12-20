import E2EHarvestStrictBudget

set_option autoImplicit false
noncomputable section
namespace AspisE2E.CostK
open AspisR1 AspisE2E.UtxoConservation

private theorem sha_square {x b c : Nat} (small : b ≤ 2^100) (cap : x ≤ c*b) :
    (x:ℚ)^2 ≤ (c:ℚ)^2 * 2^100 * (b:ℚ) := by
  have h := Nat.mul_le_mul (cap.trans (Nat.mul_le_mul_left c small)) cap
  have rate : x^2 ≤ c^2 * 2^100 * b := by
    rw [sq]
    exact h.trans_eq (by ring)
  exact_mod_cast rate


/-- Use the unrounded permutation birthday term. Above unit work
the probability ceiling suffices independently of recovery width. -/
def permutationRoom (b n : Nat) : Prop :=
  b ≤ 2^100 → n^2 ≤ 2^142 * b

theorem room_of_old_batch {Q P B K : Nat} (batch : K ≤ 260*B) :
    permutationRoom (Q + P + B) (P + 8064*K) := by
  intro small
  have cap : P + 8064*K ≤ 2^21 * (Q + P + B) := by omega
  rw [sq]
  exact (Nat.mul_le_mul (cap.trans (Nat.mul_le_mul_left _ small)) cap).trans_eq (by ring)

/-- One proof and a single driver's budget suffice for many more than 260
positions in the arithmetic. This says nothing about source coverage. -/
theorem room_at_one {P K : Nat} (width : K ≤ 2^58) :
    permutationRoom (P + 1) (P + 8064*K) := by
  intro small
  have k : 8064*K ≤ 2^71 := by omega
  by_cases h : P = 0
  · subst P
    exact (Nat.pow_le_pow_left (by omega : 0 + 8064*K ≤ 2^71) 2).trans (by norm_num)
  have hP : P^2 ≤ 2^100 * P := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have hK := Nat.pow_le_pow_left k 2
  have cross := Nat.mul_le_mul_left P k
  nlinarith only [hP,hK,cross,Nat.zero_le P]

theorem room_of_width {Q P B K : Nat} (positive : 1 ≤ B) (width : K ≤ 2^58) :
    permutationRoom (Q + P + B) (P + 8064*K) := by
  intro small
  exact (room_at_one width (by omega : P + 1 ≤ 2^100)).trans
    (Nat.mul_le_mul_left _ (by omega))

theorem quadratic_budget_small {w v n b : Nat} (one : 1 ≤ b) (small : b ≤ 2^100)
    (sha : w ≤ 11*b) (verifier : v ≤ b) (perm : n^2 ≤ 2^142*b) :
    exactSoundCost w v + epsP2Coll n + epsZeroPreimage n ≤ (b:ℚ) / 2^100 := by
  have pre := sha_square (x := w + (v+1)*1111) (c := 2233) small (by omega)
  have post := sha_square (x := w + v*1111) (c := 1122) small (by omega)
  have birthday : (n:ℚ)^2 ≤ 2^142*(b:ℚ) := by exact_mod_cast perm
  have linear : n ≤ (2^141+1)*b := by
    have h : 2*n ≤ n^2+1 := by
      cases n with
      | zero => decide
      | succ n => nlinarith [Nat.zero_le (n^2)]
    omega
  have wq : (w:ℚ) ≤ 11*b := by exact_mod_cast sha
  have vq : (v:ℚ) ≤ b := by exact_mod_cast verifier
  have nq : (n:ℚ) ≤ (2^141+1)*b := by exact_mod_cast linear
  unfold exactSoundCost BinCombinedMerkleCollision.kappa
  norm_num at pre post birthday ⊢
  linarith only [pre, post, birthday, wq, vq, nq, epsP2Coll_le_pow248 n,
    epsZeroPreimage_le_pow247 n, Nat.cast_nonneg (α := ℚ) b]

theorem quadratic_budget {w v n Q P K : Nat} {m : ℚ} (one : 1 ≤ K)
    (unit : m ≤ 1)
    (sound : m ≤ exactSoundCost w v + epsP2Coll n + epsZeroPreimage n)
    (sha : w ≤ Q + 11*K) (verifier : v ≤ K) (perm : permutationRoom (Q + P + K) n) :
    m ≤ ((Q:ℚ) + P + K) / 2^100 := by
  rw [← Nat.cast_add, ← Nat.cast_add]
  by_cases small : Q + P + K ≤ 2^100
  · exact sound.trans (quadratic_budget_small (by omega) small (by omega) (by omega) (perm small))
  apply unit.trans
  rw [one_le_div (by positivity)]
  exact_mod_cast le_of_not_ge small

theorem with_raw_bound {Q P B K v : Nat} {m : ℚ} (positive : 1 ≤ B)
    (count : v ≤ B) (unit : m ≤ 1)
    (raw : m ≤ exactSoundCost (Q + 11*B) v + epsP2Coll (P + 8064*K) +
        epsZeroPreimage (P + 8064*K)) :
    m ≤ exactSoundCost (Q + 11*B) v + epsP2Coll (P + 8064*K) +
        epsZeroPreimage (P + 8064*K) ∧
    (permutationRoom (Q + P + B) (P + 8064*K) → m ≤ ((Q:ℚ) + P + B) / 2^100) :=
  ⟨raw, fun room => quadratic_budget positive unit raw le_rfl count room⟩

#print axioms with_raw_bound
#print axioms room_of_width
#print axioms room_of_old_batch
#print axioms room_at_one
#print axioms quadratic_budget
end AspisE2E.CostK
