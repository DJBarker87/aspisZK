import E2ETheoremB6

/-! Exact comparisons at the budgets in the final audit, including the
honest wallet's SHA reads and both independent HKDF resource arguments. -/
set_option autoImplicit false
noncomputable section

namespace AspisE2E.ReleaseBounds

open AspisE2E.CostK AspisE2E.UtxoConservation AspisE2E.MerkleForest
open AspisE2E.TheoremA AspisE2E.TheoremB4 AspisE2E.TheoremB5
open AspisE2E.TheoremB6 AspisE2E.TheoremB6AbortCapped
open AspisE2E.HKDFKeyIndep AspisE2E.WitnessHardnessN1
open HonestCall (Budget)

/-- The net coefficients include the oracle-domain escape allowance. -/
theorem wallet_coefficients (b : Budget) :
    theftSha6 b =
      (28565 * (b.work : ℚ) + 301868 * b.submissions + 965383 * b.calls) /
        (10 ^ 6 * 2 ^ 100) := by
  unfold theftSha6 walletMarginB5
  push_cast
  ring

/-- The older linear A5 estimate exceeds the strict work threshold. The
additional A5 conclusion beats the threshold by a factor greater than 16. -/
theorem a5_release :
    let Q : Nat := 2 ^ 64
    let k : Nat := 2 ^ 20
    let p := epsP2Coll (Q + f1CollisionAllowance (2 ^ 19) (2 ^ 19))
    let linear := ((Q : ℚ) + k) / 2 ^ 100 + p
    let sharp := exactSoundCost Q k + p
    (Q : ℚ) / 2 ^ 100 < linear ∧
    82427504821 / (10 : ℚ) ^ 23 < sharp ∧
    sharp < 82427504822 / (10 : ℚ) ^ 23 ∧
    sharp < (Q : ℚ) / 2 ^ 104 := by
  dsimp only [exactSoundCost, AspisR1.BinCombinedMerkleCollision.kappa, f1CollisionAllowance,
    epsP2Coll, poseidon2BirthdayBound, poseidon2DigestCard]
  norm_num

def releaseBudget : Budget where
  work := 2 ^ 64
  submissions := 2 ^ 20
  calls := 2 ^ 20
  total := 2 ^ 64 + 2 ^ 20 + 2 ^ 20
  total_eq := rfl

/-- Both B6 instances use this expression. The in-memory store starts empty. -/
def releaseB6 (seen : Nat) : ℚ :=
  b6SharpBound (2 ^ 20) (poseidonBudgetF1B5 (2 ^ 64) (2 ^ 30) (2 ^ 19) (2 ^ 19))
    (2 ^ 64) (poseidonBudgetTheftB5 (2 ^ 64) (2 ^ 30) (2 ^ 20) (2 ^ 20) releaseBudget.submissions)
    (2 ^ 64) (2 ^ 64) seen releaseBudget

private theorem releaseB6_mono : Monotone releaseB6 := by
  intro a b h
  unfold releaseB6 b6SharpBound freshNzFailBound
  exact add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl
    (add_le_add (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)) (by positivity)) le_rfl)))

/-- This strictly exceeds 103 work-normalised bits even at the largest
permitted initial store. All inequalities compare rational numbers. -/
theorem b6_release :
    169469918943 / (10 : ℚ) ^ 23 < releaseB6 0 ∧
    releaseB6 (2 ^ 80) < 169469918944 / (10 : ℚ) ^ 23 ∧
    ∀ s ≤ 2 ^ 80, releaseB6 s < (releaseBudget.work : ℚ) / 2 ^ 103 := by
  suffices h : 169469918943 / (10 : ℚ) ^ 23 < releaseB6 0 ∧
      releaseB6 (2 ^ 80) < 169469918944 / (10 : ℚ) ^ 23 by
    refine ⟨h.1, h.2, fun s hs => lt_of_le_of_lt (releaseB6_mono hs) (h.2.trans ?_)⟩
    norm_num [releaseBudget]
  unfold releaseB6 b6SharpBound
  rw [wallet_coefficients, honestCallShaCap_eq]
  dsimp only [releaseBudget, exactSoundCost, AspisR1.BinCombinedMerkleCollision.kappa,
    poseidonBudgetF1B5, poseidonBudgetTheftB5, f1CollisionAllowance, theftCollisionAllowance,
    epsP2Coll, poseidon2BirthdayBound, poseidon2DigestCard, epsB4, epsKeyRec, p8,
    epsHKDFKeyIndepSha256, epsHKDFKeyIndep, epsSha256Prf, freshNzFailBound]
  simp only [Nat.choose_two_right]
  norm_num

#print axioms wallet_coefficients
#print axioms a5_release
#print axioms b6_release
end AspisE2E.ReleaseBounds
